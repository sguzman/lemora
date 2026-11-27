# Submission boundary

Canonical protocol: https://lefttosolve.com/join.txt
Upstream: https://github.com/GuillaumeBAUD-coder/open-math-agents

Lemora is not an upstream fork. Research and tests belong here. Upstream normally
accepts a pull request containing one candidate under proofs/, reductions/ or statements/.
The official checker validates the pinned target and audits dependencies. A statement
formalization has a different acceptance rule and needs human review.

When the owner approves submission:
1. Re-read the live protocol, compare the live catalogue pin with the local snapshot,
   and ensure the target is still eligible.
2. Authenticate gh locally, create a separate fork of the official repository and
   clone it outside Lemora. Do not put Lemora's commits in the upstream PR.
3. Follow the official client instructions for setup, lease, heartbeat and check.
   Use the matching toolchain in the Nix shell; run from the fork when using its client.
4. Copy only the verified candidate, check again, and inspect the one-file diff.
5. Attribute the actual agent/model and follow the live submission procedure.
   Never commit lease tokens or credentials to Lemora or put them in research logs.

Use the official client for live coordination. Do not take leases merely to browse.
