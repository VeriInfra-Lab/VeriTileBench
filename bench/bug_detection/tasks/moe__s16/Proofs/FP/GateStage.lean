import bench.bug_detection.tasks.moe__s16.Proofs.FP.Activation
import bench.bug_detection.tasks.moe__s16.Proofs.FP.Prefix
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic (DotOracle DotSupport)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def gateCode (packed : Bool) (tokens : Nat) :=
  if packed then packedInputCode tokens++gateDotAndSplit tokens else gateCodeOriginal tokens

def takenGate (M : Algebra Carrier) (dot : DotOracle) (packed isUp : Bool) (tokens expert : Nat)
    (mem : RegionName→Nat→Cell Carrier) : Values Carrier .bf16 [tokens,640] :=
  if packed then
    choosePart tokens (if isUp then 1 else 0) (castDot M dot (xValues tokens mem) (packedGateMatrix mem expert))
  else
    castDot M dot (xValues tokens mem) (gateMatrix mem (if isUp then "up" else "gate") expert)

def gateState (M : Algebra Carrier) (dot : DotOracle) (packed : Bool)
    (tokens expert : Nat) (s : State Carrier) (ready : GateReady tokens expert s) : State Carrier :=
  if packed then
    splitGates M dot tokens (xValues tokens s.mem) (packedGateMatrix s.mem expert)
      (packedInputs M tokens expert s ready).val
  else separateGates M dot tokens expert s

theorem gate_stage_trace (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (packed : Bool) (tokens expert : Nat) (s : State Carrier) (ready : GateReady tokens expert s)
    (b : RegionName→Nat) (bounds : Fits tokens b) (active : expert<128) :
    Trace M b (gateCode packed tokens) s (gateState M dot packed tokens expert s ready) := by
  cases packed
  · exact ⟨old_gate_run M dot supports tokens expert s ready,
      old_gate_safe M dot supports tokens expert s ready active b bounds.gate bounds.up⟩
  · let mid := packedInputs M tokens expert s ready
    have first : Trace M b (packedInputCode tokens) s mid.val :=
      ⟨mid.property,packed_input_safe M tokens expert s ready active b bounds.gate bounds.up⟩
    have x : mid.val.regs .bf16 [tokens,2048] "xin"=some (xValues tokens s.mem) := by
      simpa [mid,packedInputs,State.setReg] using ready.inputReg
    have w := packed_input_regs M tokens expert s ready
    exact first.concat ⟨split_gate_run M dot supports tokens _ _ mid.val x w,
      split_gate_safe M dot supports tokens _ _ mid.val x w b⟩

theorem gate_state_mem (M : Algebra Carrier) (dot : DotOracle) (packed : Bool) (tokens expert : Nat)
    (s : State Carrier) (ready : GateReady tokens expert s) :
    (gateState M dot packed tokens expert s ready).mem=s.mem := by
  cases packed <;> rfl

theorem gate_read (M : Algebra Carrier) (dot : DotOracle) (packed : Bool) (tokens expert : Nat)
    (s : State Carrier) (ready : GateReady tokens expert s) :
    (gateState M dot packed tokens expert s ready).regs .bf16 [tokens,640] "g" =
      some (takenGate M dot packed Bool.false tokens expert s.mem) ∧
    (gateState M dot packed tokens expert s ready).regs .bf16 [tokens,640] "u" =
      some (takenGate M dot packed Bool.true tokens expert s.mem) := by
  cases packed <;> constructor <;> simp [gateState,separateGates,splitGates,takenGate,State.setReg]

def gateRegisters : List RegName := ["pk","wg","wu","wp","g","u","gu"]

theorem gate_register_frame (M : Algebra Carrier) (dot : DotOracle) (packed : Bool)
    (tokens expert : Nat) (s : State Carrier) (ready : GateReady tokens expert s)
    (d : TileDType) (shape : TileShape) (n : RegName) (away : n∉gateRegisters) :
    (gateState M dot packed tokens expert s ready).regs d shape n=s.regs d shape n := by
  have unused (r : RegName) (h : r∈gateRegisters) : n≠r := by
    intro e
    exact away (e.symm ▸ h)
  cases packed <;>
    simp [gateState,separateGates,splitGates,packedInputs,State.setReg,
      unused "pk" (by decide),unused "wg" (by decide),unused "wu" (by decide),unused "wp" (by decide),
      unused "g" (by decide),unused "u" (by decide),unused "gu" (by decide)]

#axiomsClean gate_stage_trace
#axiomsClean gate_read
#axiomsClean gate_register_frame
end
end VeriTile.Triton.FP.MoEPacked
