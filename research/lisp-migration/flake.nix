{
  description = "Lemora migration parity lab (same Nixpkgs pin)";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
  outputs = { self, nixpkgs }: {
    devShells.x86_64-linux.default = let
      pkgs = import nixpkgs { system = "x86_64-linux"; };
    in pkgs.mkShell { packages = [ (pkgs.sbcl.withPackages (ps: [ ps.fiveam ])) pkgs.rustc pkgs.cargo pkgs.time ]; };
  };
}
