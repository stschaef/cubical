{
  description = "Cubical Agda (built with Mikan)";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
  inputs.flake-utils.url = "github:numtide/flake-utils";
  inputs.flake-compat = {
    url = "github:edolstra/flake-compat";
    flake = false;
  };

  # Mikan is 1lab's fork of Agda. It is a (mostly) drop-in replacement for
  # cubical Agda: same `.agda-lib`/`AGDA_DIR`/`libraries` machinery and the
  # same `--build-library`/`--library-file` flags. The only user-visible
  # difference is that the executable is called `mikan`, not `agda`.
  # See https://codeberg.org/1lab/mikan
  inputs.mikan.url = "git+https://codeberg.org/1lab/mikan?ref=main";

  outputs = { self, flake-compat, flake-utils, nixpkgs, mikan }:
    let
      inherit (nixpkgs.lib) cleanSourceWith hasSuffix optionalString;

      overlay = final: prev:
        let
          # The prebuilt Mikan executable. `meta.mainProgram = "mikan"`, which
          # the agda build-support threads through everywhere, so the resulting
          # wrappers and library builds all invoke `mikan` rather than `agda`.
          mikanBare = mikan.packages.${final.stdenv.hostPlatform.system}.default;

          # nixpkgs' generic agda library build-support, instantiated with
          # Mikan standing in for Agda. Gives us `withPackages` for free.
          agdaLib = final.callPackage "${final.path}/pkgs/build-support/agda" {
            Agda = mikanBare;
            # `ghcWithPackages` is not a top-level attribute, so callPackage
            # cannot supply it automatically. We pass `ghc = null` to
            # `withPackages` below, so this is never actually forced.
            inherit (final.haskellPackages) ghcWithPackages;
            # Only used for lazily-evaluated passthru.tests, which we never force.
            self = final.agdaPackages;
          };
        in
        {
          inherit mikanBare;

          cubical = final.stdenv.mkDerivation rec {
            pname = "cubical";
            version = "0.9";

            src = cleanSourceWith {
              filter = name: _type: !(hasSuffix ".nix" name);
              src = ./.;
            };

            LC_ALL = optionalString (!final.stdenv.hostPlatform.isDarwin) "C.UTF-8";

            nativeBuildInputs = [ mikanBare ];

            # Type-check the whole library with Mikan via `--build-library`.
            # We call the `check` target directly (not `build`, which drops
            # AGDA_FLAGS) so we can pass parallelism: `-j0` = auto (all cores),
            # `+RTS -N` so GHC's runtime actually uses multiple OS threads.
            # AGDA_FLAGS replaces the default `-W error`, so Mikan's harmless
            # "redundant option" warnings (--cubical/--guardedness) aren't fatal.
            buildPhase = ''
              runHook preBuild
              make AGDA_BIN=mikan AGDA_FLAGS="-j0 +RTS -N -RTS" check
              runHook postBuild
            '';

            # Copy sources, the `.agda-lib`, and the generated interface files,
            # preserving directory structure. Note that Mikan writes interfaces
            # as `.mki` under `_build/<version>/mikan/` (NOT `.agdai` under
            # `_build/<version>/agda/` like stock Agda). Shipping these is what
            # lets downstream libraries reuse cubical read-only instead of
            # re-type-checking it (and failing to write into /nix/store).
            installPhase = ''
              runHook preInstall
              mkdir -p $out
              find \( -name '*.agda' -or -name '*.agda-lib' -or -name '*.agdai' -or -name '*.mki' \
                   -or -name '*.lagda' -or -name '*.lagda.md' -or -name '*.lagda.org' \
                   -or -name '*.lagda.rst' -or -name '*.lagda.tex' -or -name '*.lagda.typ' \) \
                -exec cp -p --parents -t "$out" {} +
              runHook postInstall
            '';

            # Consumed by `agdaLib.withPackages` to build the `--library-file`.
            passthru = {
              isAgdaDerivation = true;
              libraryName = "cubical";
              libraryFile = "cubical.agda-lib";
            };

            meta = {
              description = "An experimental library for Cubical Agda, built with Mikan";
              homepage = "https://github.com/agda/cubical";
              license = "MIT License";
            };
          };

          # Mikan wrapped so `--library-file` already points at this cubical.
          # `ghc = null` keeps `--with-compiler` out of the wrapper (we only
          # type-check) and avoids pulling a GHC into the closure.
          mikanWithCubical = agdaLib.withPackages {
            pkgs = [ final.cubical ];
            ghc = null;
          };
        };

      overlays = [ overlay ];
    in
    { overlays.default = overlay; } //
    flake-utils.lib.eachDefaultSystem (system:
      let pkgs = import nixpkgs { inherit system overlays; };
      in {
        packages = {
          inherit (pkgs) cubical mikanWithCubical;
          mikan = pkgs.mikanBare;
          default = pkgs.cubical;
        };

        # Dev shell: Mikan + fix-whitespace, with `AGDA_BIN=mikan` so the
        # GNUmakefile drives Mikan. Build/type-check the library with
        # `make build` (or `make AGDA_BIN=mikan build`).
        devShells.default = pkgs.mkShell {
          AGDA_BIN = "mikan";
          nativeBuildInputs = [
            pkgs.mikanBare
            pkgs.haskellPackages.fix-whitespace
          ];
        };
      });
}
