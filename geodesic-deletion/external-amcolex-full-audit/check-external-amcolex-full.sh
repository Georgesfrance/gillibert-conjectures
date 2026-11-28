#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/geodesic-deletion/audit-amcolex-full'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean -j1 -M12000 --root="$task" -o "$task/OMAStatements/S_gillibert_geodesic_deletion.olean" "$task/OMAStatements/S_gillibert_geodesic_deletion.lean" > "$task/statement-interface.log" 2>&1
cat "$task/statement-interface.log"
sha256sum "$task/ExternalAmcolexFull.lean"
lean -j1 -M12000 --root="$task" -o "$task/ExternalAmcolexFull.olean" "$task/ExternalAmcolexFull.lean" > "$task/foreign-proof-check.log" 2>&1
cat "$task/foreign-proof-check.log"
lean -j1 -M12000 --root="$task" "$task/AuditAxioms.lean" > "$task/axiom-audit.log" 2>&1
cat "$task/axiom-audit.log"
