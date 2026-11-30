import bench.bug_detection.tasks.attn_softcap_missing.Proofs.FP.Words
namespace VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def qPayload (offset : Nat) : FP.Value .bf16 := if offset%128=0 then big16 else zero16
def keyPayload (offset : Nat) : FP.Value .bf16 := if offset=0 then big16 else zero16
def vPayload (offset : Nat) : FP.Value .bf16 := if offset/128%64=0 then one16 else zero16

def witnessState : State Carrier where
  mem := fun q offset => Cell.mk .bf16
    (value16 (if q="q" then qPayload offset else if q="k" then keyPayload offset
      else if q="v" then vPayload offset else zero16))
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

theorem q_at (row : Fin 64) (k : Fin 128) :
    Cell.read .bf16 (witnessState.mem "q" (row.val*128+k.val)) = value16 (qWord k) := by
  have off : (row.val*128+k.val)%128=k.val := by omega
  simp [witnessState,qPayload,qWord,off]

theorem key_at (key : Fin 64) (k : Fin 128) :
    Cell.read .bf16 (witnessState.mem "k" (key.val*128+k.val)) = value16 (kWord key k) := by
  have off : key.val*128+k.val=0 ↔ key.val=0 ∧ k.val=0 := by omega
  simp [witnessState,keyPayload,kWord,qWord,off]
  split <;> simp_all

theorem value_at (row : Fin 64) (k : Fin 128) :
    Cell.read .bf16 (witnessState.mem "v" (row.val*128+k.val)) = value16 (vWord row) := by
  have off : (row.val*128+k.val)/128%64=row.val := by omega
  simp [witnessState,vPayload,vWord,off]

#axiomsClean q_at
#axiomsClean key_at
#axiomsClean value_at
end
end VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
