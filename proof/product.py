"""Partition all 256 values of the second factor and symbolically check the remaining two inputs for each factor."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]


def verify(values):
    with tempfile.TemporaryDirectory(dir=root/"build") as directory:
        source = Path(directory)/"product.c"
        entry = f"factors_{values.start}_{values.stop-1}"
        calls = "".join(f"    check_product({n});\n" for n in values)
        source.write_text(f'#include "core.c"\nvoid {entry}(void) {{\n'+calls+'}\n')
        subprocess.run([root/"build/tmc","--engine","independent","-Isrc","-Itests",source,entry],
                       cwd=root,check=True)
        return values


groups = [range(i,i+16) for i in range(0,256,16)]
with ThreadPoolExecutor(max_workers=8) as pool:
    if [n for group in pool.map(verify,groups) for n in group]!=list(range(256)):
        raise RuntimeError("incomplete product verification")
print("PASS check_product (256 factors)")
