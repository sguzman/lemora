{
  description = "Lemora Common Lisp symbolic search engine";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
      each = nixpkgs.lib.genAttrs systems;
    in {
      packages = each (system:
        let
          pkgs = import nixpkgs { inherit system; };
          lemoraSearch = pkgs.sbcl.buildASDFSystem {
            pname = "lemora-search";
            version = "0.1.0";
            src = ./.;
            systems = [ "lemora-search" ];
            lispLibs = [ ];
          };
          runtime = pkgs.sbcl.withPackages (_: [ lemoraSearch ]);
          cli = pkgs.writeShellScriptBin "lemora-search" ''
            exec \${runtime}/bin/sbcl --noinform --no-userinit --no-sysinit \\
              --script \${./cli.lisp} "$@"
          '';
        in {
          default = cli;
          lemora-search = lemoraSearch;
          lemora-search-cli = cli;
          sbcl = runtime;
        });
      apps = each (system:
        let cli = self.packages.\${system}.lemora-search-cli;
        in { default = { type = "app"; program = "\${cli}/bin/lemora-search"; }; });
      checks = each (system:
        let
          pkgs = import nixpkgs { inherit system; };
          tests = pkgs.sbcl.withPackages (ps: [ ps.fiveam ]);
        in {
          unit = pkgs.runCommand "lemora-common-lisp-tests" { nativeBuildInputs = [ tests ]; } ''
            export HOME="$TMPDIR/home"
            mkdir -p "$HOME"
            cd \${self}
            sbcl --noinform --no-userinit --no-sysinit --script run-tests.lisp
            touch "$out"
          '';
          cli-smoke = pkgs.runCommand "lemora-cli-smoke" {
            nativeBuildInputs = [ self.packages.\${system}.lemora-search-cli ];
          } ''
            lemora-search help
            test "$(lemora-search inspect S | grep '^leaves=')" = "leaves=1"
            test "$(lemora-search reach S S 0 | tr -d '\\r')" = yes
            test "$(lemora-search reach S ASS 100 | tr -d '\\r')" = no
            touch "$out"
          '';
          release = self.packages.\${system}.lemora-search-cli;
        });
      devShells = each (system:
        let pkgs = import nixpkgs { inherit system; };
        in {
          default = pkgs.mkShell {
            packages = [
              (pkgs.sbcl.withPackages (ps: [ ps.fiveam ]))
              pkgs.rustc pkgs.cargo pkgs.time pkgs.git
            ];
          };
        });
    };
}
