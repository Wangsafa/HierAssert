# HierAssert

HierAssert generates SystemVerilog Assertions (SVA) for synthesizable RTL. It builds a hierarchy of system goals (L0), module responsibilities (L1), functional operations (L2), and case branches (L3) from the specification and elaborated RTL. It ranks signals by their structural role and uses DeepSeek Flash (`deepseek-flash`) to propose checks for each operation. Additional rounds target effects that still lack checks. General RTL analysis also extracts reset and priority checks.

## Quick start

Run these commands from the repository root. The project was tested with Python 3.12.

```sh
python -m pip install -r requirements.txt
python -m hierassert generate --case examples/counter/case.json --out results/counter-inventory --inventory-only
```

HierAssert uses Yosys from `PATH` or the executable specified by `HIERASSERT_YOSYS`, with YoWASP Yosys as the fallback. A PDF specification requires `pdftotext`. UTF-8 text and Markdown specifications work directly.

To generate assertions, put your DeepSeek key in a local `api-key.txt` or pass the key file with `--key`.

```sh
python -m hierassert generate --case examples/counter/case.json --out results/counter --rounds 2
```

Generation sends specification text and RTL context to DeepSeek. Keep key files and generated archives with private design data outside version control.

## Add a design

Use the [example case](examples/counter/case.json) as a template. Set `top` to the top-level module name, `rtl` to the source directory, and `spec` to the specification file. Both paths are relative to the case file. Use `rtl_files` to specify a source list relative to the RTL directory. The `clock` and `reset` objects map module names to their clock signal and active-reset expression.

`--rounds` limits the number of generation rounds. `--workers` controls model concurrency and `--batch-size` limits the number of operations per request. Use `python -m hierassert generate --help` for the full list of options.

`--inventory-only` elaborates the RTL and ranks targets without a model call. Check `details/inventory.json` and `details/coverage.json` for unsupported scopes, such as a module with multiple local clock domains. By default, `assertion_instance_mode` uses representatives if at least 64 repeated combinational instances can be omitted. Set it to `"all"` in the case file for per-instance export.

## Outputs

| Path | Contents |
| --- | --- |
| `assertions.sv` | Bare SVA with elaborated instance paths. Include this file inside the design's top module. |
| `report.md` and `syntax_check.log` | Slang syntax and elaboration counts and candidate diagnostics. |
| `details/deepseek/` and `details/rejected.json` | Archived model requests and original responses, plus records of rejected candidates. |
| `details/hierarchy.json`, `details/signal_plan.json`, and `details/coverage.json` | Functional hierarchy, ranked targets, and the effects that each assertion constrains. |
| `antecedent_covers.sv` and `behavior_contracts.sv` | Antecedent cover properties and the deterministic reset and priority subset, when available. |

Slang checks syntax and elaboration against the RTL. Use a formal verification tool for proof.

## Source files

| File | Purpose |
| --- | --- |
| `hierassert/__init__.py` | Defines the package. |
| `hierassert/__main__.py` | Exposes the generation command and its options. |
| `hierassert/architecture.py` | Groups operations, schedules generation, and checks and exports SVA. |
| `hierassert/composition.py` | Generates L0 anchors and checks bounded implication and trigger reachability with Yosys SAT. |
| `hierassert/behavior_contracts.py` | Extracts reset and priority checks from RTL. |
| `hierassert/features.py` | Resolves optional design features from elaborated parameters. |
| `hierassert/generate.py` | Reads specifications, plans architectural goals, and calls DeepSeek. |
| `hierassert/rtl.py` | Elaborates the design and indexes source regions and dependencies. |
| `hierassert/signal_binding.py` | Performs RTL signal binding by identifying and matching relevant signals across modules based on the RTL dependency graph. |
| `hierassert/structure.py` | Checks assertion expressions against RTL-driven effects. |
| `hierassert/vc.py` | Validates and deduplicates verification conditions and qualifies signal paths. |
