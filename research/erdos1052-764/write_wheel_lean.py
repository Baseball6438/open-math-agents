"""Turn computed residues into self-contained, kernel-checked transition proofs."""
import json
from pathlib import Path
D=Path(__file__).parent
pts=json.loads((D/'wheelpoints.json').read_text())
chunk=25
def pair(v):
    return f'({v[0]},{v[1]})'
header='''import BlockSieve

namespace Baseball6438.Erdos1052.Wheel
open Baseball6438.Pell
set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''
def module(lo):
    return f'WheelPart{lo:04d}'
for lo in range(0,1001,chunk):
    hi=min(lo+chunk,1001)
    lines=[header,f'theorem window_{lo} (initial : stage {lo} = {pair(pts[lo])}) :',f'    stage {hi} = {pair(pts[hi])} := by']
    for i in range(lo+1,hi+1):
        prev='initial' if i==lo+1 else f'step{i-1}'
        lines += [f'  have step{i} : stage {i} = {pair(pts[i])} := by',f'    rw [stage, {prev}]', '    decide +kernel']
    lines+= [f'  exact step{hi}', '', 'end Baseball6438.Erdos1052.Wheel','']
    (D/(module(lo)+'.lean')).write_text('\n'.join(lines))
imports='\n'.join(f'import {module(lo)}' for lo in range(0,1001,chunk))
lines=[imports,header.split('import BlockSieve')[1],f'private theorem initial_stage : stage 0 = {pair(pts[0])} := by decide +kernel', 'theorem wheel_gcd : Nat.gcd cofactor ((stage 1001).1+cofactor-1) = 1 := by', '  have s0 := initial_stage']
for lo in range(0,1001,chunk):
    hi=min(lo+chunk,1001)
    lines+=[f'  have s{hi} := window_{lo} s{lo}']
lines+=['  rw [s1001]','  decide +kernel','end Baseball6438.Erdos1052.Wheel','']
(D/'WheelFinal.lean').write_text('\n'.join(lines))
