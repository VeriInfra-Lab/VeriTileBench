import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At811

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.candidate.surfaceBody
noncomputable abbrev limits := BufferBounds.bounds
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices List.finRange


namespace At811

private def port_candidate_vmm_1  : RegionName := "candidate_vmm_1"
private def port_candidate_vcat_5  : RegionName := "candidate_vcat_5"
private def port_candidate_vcat_26  : RegionName := "candidate_vcat_26"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1
  let port_candidate_vcat_5 := port_candidate_vcat_5
  let port_candidate_vcat_26 := port_candidate_vcat_26
  triton {
    r162_z = tl.arange($(n))
    r162_value = tl.where((r162_z % $(192)) < $(128), tl.load($(port_candidate_vmm_1) + ((((((((r162_z / $(1536)) % $(32)) * $(1024)) + (((r162_z / $(192)) % $(8)) * $(128)) + ((r162_z % $(192)) - $(0)) + $(196608)) / $(1024)) % $(288)) * $(1536)) + (((((((r162_z / $(1536)) % $(32)) * $(1024)) + (((r162_z / $(192)) % $(8)) * $(128)) + ((r162_z % $(192)) - $(0)) + $(196608)) / $(128)) % $(8)) * $(192)) + (((((r162_z / $(1536)) % $(32)) * $(1024)) + (((r162_z / $(192)) % $(8)) * $(128)) + ((r162_z % $(192)) - $(0)) + $(196608)) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vcat_5) + ((((((((r162_z / $(1536)) % $(32)) * $(512)) + (((r162_z / $(192)) % $(8)) * $(64)) + ((r162_z % $(192)) - $(128)) + $(98304)) / $(64)) % $(8)) * $(18432)) + (((((((r162_z / $(1536)) % $(32)) * $(512)) + (((r162_z / $(192)) % $(8)) * $(64)) + ((r162_z % $(192)) - $(128)) + $(98304)) / $(512)) % $(288)) * $(64)) + (((((r162_z / $(1536)) % $(32)) * $(512)) + (((r162_z / $(192)) % $(8)) * $(64)) + ((r162_z % $(192)) - $(128)) + $(98304)) % $(64))), dtype=tl.bfloat16))
    r162_value = r162_value.to(tl.bfloat16)
    r162_value = tl.broadcast_to(r162_value, [$(n)])
    tl.store($(port_candidate_vcat_26) + r162_z, r162_value)
  }

private theorem exact_source  : (code 49152).surfaceBody = slice body 811 5 := by
  rfl

private def form (n : Nat) : PanelPointwise.Form n :=
  ⟨"r162_z","r162_value",⟨"candidate_vcat_26"⟩,PanelPointwise.expression n ((code n).surfaceBody.drop 1),by decide⟩

private theorem form_source (n : Nat) : PanelPointwise.code (form n) = (code n).surfaceBody := by
  simp [form,PanelPointwise.expression,code,ComputeKernel.surfaceBody]
  try rfl

private theorem read (M : Algebra Word) (n : Nat) (s : State Word) :
    evalExpr (model M) (form n).rhs (PanelPointwise.axes (form n) s) =
      some (fun i => PanelQuery.word 196608 98304 s i.1.val) := by
  simp [form,PanelPointwise.expression,PanelPointwise.axes,code,ComputeKernel.surfaceBody,evalExpr,
    evalOp_unfold,State.setReg,bop,numeric,natLt,numericLt,integralFloorDiv,integralMod,
    Broadcast.leftIndex,Broadcast.rightIndex,Region.cast,PanelQuery.word,PanelQuery.headAddress,PanelQuery.rotaryAddress,
    port_candidate_vmm_1,port_candidate_vcat_5]
  try rfl

private theorem safeRead (M : Algebra Word) (n : Nat) (s : State Word) :
    Safety.safeExpr (model M) limits (PanelPointwise.axes (form n) s) (form n).rhs := by
  simp [form,PanelPointwise.expression,PanelPointwise.axes,code,ComputeKernel.surfaceBody,
    Safety.safeExpr,Safety.safeOp.eq_def,Safety.safeAddress,Safety.addressSafe,Safety.safeMask,Safety.maskActive,
    evalOp_unfold,State.setReg,bop,numeric,natLt,numericLt,integralFloorDiv,integralMod,
    Broadcast.leftIndex,Broadcast.rightIndex,Region.cast]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 442368 ≤ limits port_candidate_vmm_1)
    simpa [PanelQuery.headAddress] using PanelQuery.head_bound 196608 i.val
  · intro i
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 147456 ≤ limits port_candidate_vcat_5)
    simpa [PanelQuery.rotaryAddress] using PanelQuery.rotary_bound 98304 i.val

def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model M) (code n).surfaceBody s = some t} :=
  ⟨_,(form_source n) ▸ PanelPointwise.ran M (form n) s _ (read M n s)⟩

theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 811 5) s (evaluate M 49152 s).val := by
  refine pin ⟨(evaluate M 49152 s).property,?_⟩ exact_source
  rw [← form_source]
  exact PanelPointwise.safe M (form 49152) limits s _ (read M 49152 s) (safeRead M 49152 s) (by decide +kernel)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 811 5) s t := ⟨_,evaluate_trace M s⟩

theorem readback (M : Algebra Word) (n : Nat) (s : State Word) (i : Nat) (live : i < n) :
    (evaluate M n s).val.mem "candidate_vcat_26" i = Cell.mk .bf16 (PanelQuery.word 196608 98304 s i) := by
  exact PanelPointwise.readback (form n) s (fun j => PanelQuery.word 196608 98304 s j.1.val) ⟨i,live⟩
#axiomsClean readback
#axiomsClean execute
#axiomsClean evaluate_trace
end At811
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At811
