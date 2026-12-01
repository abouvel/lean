# Bounded agent run

```text
artifact_id: 2026-11-30-stateless
experiment_id: run-001
condition: stateless
task_id: three-customer-gpu-allocation
model: gpt-6.1-sol
reasoning_effort: medium
starting_commit: 49e10ea5e821ca3d6d95dda76e7b6d36313601a7
artifact_snapshot: {'experiments/exp-040-gpu-allocation/protocol.json': '32cea99be9667dbd6d747469c7b2d3fd2e16d253d9e85609afef289b1ef8f816', 'experiments/exp-040-gpu-allocation/run-001/evaluator/REVIEWER.txt': '4de3498e4d0bce3aee4dde7dbe0ea55e6bee441fa51d46e0194f2ad41b586a05', 'experiments/exp-040-gpu-allocation/run-001/evaluator/Research.lean': 'cde6db415a0bb4f48616881e996c74d28d73620487ff087b0c29fb9aad893697', 'experiments/exp-040-gpu-allocation/run-001/evaluator/lake-manifest.json': '504c0a3c7e4f543bd5786d646e64d3549e5e8e8a226f0edca597bc684d5b5939', 'experiments/exp-040-gpu-allocation/run-001/evaluator/lakefile.toml': 'f7a30d07baaa36a9569f8abb86d35e55c74e7f8075a3d33a203217f5efc9a909', 'experiments/exp-040-gpu-allocation/run-001/evaluator/lean-toolchain': 'db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028', 'experiments/exp-040-gpu-allocation/run-001/evaluator/requirements.json': 'afd2246e1af880576edbbc2857a8a39e908174c0138996df23618c1abae03eb0', 'experiments/exp-040-gpu-allocation/run-001/evaluator/verify.sh': 'dc05e34574ee64fdd628f5a14fd3b5d5fbbe09d499f82eb3ce73181ff7d15ef6', 'experiments/exp-040-gpu-allocation/run-001/experiment.json': 'ca0640d2255d8260aa7427213c80b205643c7d3be8da55871d2901abe040c18a', 'experiments/exp-040-gpu-allocation/run-001/inputs/PROMPT.txt': '56e975e2a4986cd510fd77d6a477c612ce20d3c505434d0c38e6837148ea5b3d', 'experiments/exp-040-gpu-allocation/run-001/inputs/source.pdf': 'ee4efd1290c184537476a440a9be47162545fce71744d22f29b5c7854001d200', 'experiments/exp-040-gpu-allocation/run-001/inputs/source.txt': 'f2f6657d80e5a9c847b499f9561b0f664e8769693e1e2c3b9f9c1c09cf8a094c', 'experiments/exp-040-gpu-allocation/run-001/stateless/workspace/Research/Submission.lean': '1015f8f4676a27ea63780b30cc916712232857097b2bdf635dc61cb949c107fb', 'experiments/exp-040-gpu-allocation/run-001/stateless/workspace/Research.lean': 'cde6db415a0bb4f48616881e996c74d28d73620487ff087b0c29fb9aad893697', 'experiments/exp-040-gpu-allocation/run-001/stateless/workspace/lake-manifest.json': '504c0a3c7e4f543bd5786d646e64d3549e5e8e8a226f0edca597bc684d5b5939', 'experiments/exp-040-gpu-allocation/run-001/stateless/workspace/lakefile.toml': 'f7a30d07baaa36a9569f8abb86d35e55c74e7f8075a3d33a203217f5efc9a909', 'experiments/exp-040-gpu-allocation/run-001/stateless/workspace/lean-toolchain': 'db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028', 'experiments/exp-040-gpu-allocation/run.py': '6035d4ab431cf7cbccae0738472bac42a04d07069d6b13fbaa66d419616f5c26', 'experiments/exp-040-gpu-allocation/source.txt': 'f2f6657d80e5a9c847b499f9561b0f664e8769693e1e2c3b9f9c1c09cf8a094c', 'pipeline/ExtractContext.lean': 'bb1dd9980d3d02547eee7594a905a2bc8dea8a15d93f1c2eb6c4ab17f465c047', 'pipeline/agent.py': '3645e7d35478b2b8558d45ebe4e906e073bab41b24d778cef8076114bc7a8597', 'pipeline/artifacts.py': '1810bfca20ddbceecf9995021e099492eb2d7abd092ef1d063f03e903282fd82', 'pipeline/batch.py': '4c46cd4ebac4d5f7e1f2f5e5363c0bb3fb444a85f4cb231d8e9bc234d5503125', 'pipeline/binary_tree_control.py': '75d0f5256861fdd30725b19520c0a5a1d9211f9862768d79d44c39a8857dd821', 'pipeline/critic.py': '21d211337c58d3a8d0ec872120454c8360f1b6f0ae25d40b24d4486c6be65acf', 'pipeline/critic_benchmark.py': '4f05b57d833bd276a26f193570b88fe2eba0f6931f4b911f531526514714d3a8', 'pipeline/diagnostics.py': 'af149142f285148159f13b1de30afc1b633a7e19c34b140edb276d24cde22ea2', 'pipeline/docker/Dockerfile': '9f9c499509672ebbfeb1817521c175861dd3eb722d85d0ab1da884e604e991d1', 'pipeline/docker/Dockerfile.ready': '8fba11b7730c46a8b41dfdc98c9c56efdff4c1a28227e1a00d3eb96369fdc8ba', 'pipeline/docker/proxy.py': '2e79cf96635643f540385207755ad37c3c4265795929cbb63ae2e85e9b63e72b', 'pipeline/engine.py': '0ebb6552c762f39fd02aca10f02396dc0cf60c9d761c26a9b5b6e5dd3871d9b9', 'pipeline/formal_context.py': '1d3709a26f9a47b15cafdb94efc87e2749efd1852a8406aff941d64ddbb42232', 'pipeline/metrics.py': '6d1d2a050c2587b71769e421ac6cc4716cbe23b69a20745b8b74db9c6d1134fd', 'pipeline/passes.py': '64f69de89565040fe9b3d565ad004ca16d94739f6841ee2726e7526c5f0ca6db', 'pipeline/replay_construction_reviews.py': '1c789bbb9cbf6c88202a65894017b05964482a6f358cf70640ba731f7047d4df', 'pipeline/resources.py': '1cf72ddc6cedefbe93d7d41199e355e163a95c69d8368570cdd5b5c32eef41c9', 'pipeline/role_agent.py': '3fe71ebd480677b341ac2a605cb1b0239fe7a33b7c2a9971f0ff9dc5703d6811', 'pipeline/roles.py': 'a8b617a852b9396ce718b4cce41f381251f5361e0bd369ba7342eb755d7ffb81', 'pipeline/roundtrip.py': '8e905a3cb82cd9fe95e904f7009628f974bacb9a83ea7c20e5d182d5fa927ad1', 'pipeline/run.py': 'f3cded5e463088b6134d9e0f9308a4f3a3efb4f510ec26c92ec2e423ea3c85d2', 'pipeline/smoke_model.py': '3dabe73c64b0b4c13fc04a31d9a82d4f4cad4452d2583c69869be70f72a9ae53', 'pipeline/stages.py': 'f1443edb8dd90cfcb4e682e8242b88404481ed2059a63ce1f8b934bede55cb9b', 'pipeline/verify.py': 'a885c2c7c297d10497410e7389bace1e53255b7bee3cee2f686d5c9c39c22f8d', 'pipeline/verify.sh': 'dc05e34574ee64fdd628f5a14fd3b5d5fbbe09d499f82eb3ce73181ff7d15ef6', 'pipeline/worker.py': '5c8e48b990f4dc0ef8b6f8dd7e1249ee8d52a932567539b0e5d9e3e1cfbbc913'}
retrieved_artifacts: []
verification_command: bash pipeline/verify.sh
success: True
status: verified
memory_mode: stateless
```

## Request

Compare equal fixed pass budgets, with and without frozen artifacts.

## Target

three-customer-gpu-allocation

## Result

accepted

## Decisions and reasoning

Only verifier/critic evidence authorizes acceptance. Uncertain or invalid reviews stop for attention.

## What worked

See pass-level evidence; no benefit inferred automatically.

## What failed

See recorded failed gates and diagnostics; infrastructure failures are separate.

## Reusable observations

Not promoted. Any candidate lesson needs review and answer-leakage checks.

## Evidence

[Structured run record](2026-11-30-stateless.json)

## Remaining limitations

External-memory reuse only; no weight learning or causal conclusion. Human semantic sign-off not claimed.

## Metrics

Unknown measurements remain unknown; see the JSON record.

