import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At969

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


namespace At969

private def port_candidate_vmm_1  : RegionName := "candidate_vmm_1"
private def port_candidate_vcat_5  : RegionName := "candidate_vcat_5"
private def port_candidate_vcat_32  : RegionName := "candidate_vcat_32"

private def codeWithBases (n headBase rotaryBase : Nat)  : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1
  let port_candidate_vcat_5 := port_candidate_vcat_5
  let port_candidate_vcat_32 := port_candidate_vcat_32
  triton {
    r194_z = tl.arange($(n))
    r194_value = tl.where((r194_z % $(192)) < $(128), tl.load($(port_candidate_vmm_1) + ((((((((r194_z / $(1536)) % $(32)) * $(1024)) + (((r194_z / $(192)) % $(8)) * $(128)) + ((r194_z % $(192)) - $(0)) + $(headBase)) / $(1024)) % $(288)) * $(1536)) + (((((((r194_z / $(1536)) % $(32)) * $(1024)) + (((r194_z / $(192)) % $(8)) * $(128)) + ((r194_z % $(192)) - $(0)) + $(headBase)) / $(128)) % $(8)) * $(192)) + (((((r194_z / $(1536)) % $(32)) * $(1024)) + (((r194_z / $(192)) % $(8)) * $(128)) + ((r194_z % $(192)) - $(0)) + $(headBase)) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vcat_5) + ((((((((r194_z / $(1536)) % $(32)) * $(512)) + (((r194_z / $(192)) % $(8)) * $(64)) + ((r194_z % $(192)) - $(128)) + $(rotaryBase)) / $(64)) % $(8)) * $(18432)) + (((((((r194_z / $(1536)) % $(32)) * $(512)) + (((r194_z / $(192)) % $(8)) * $(64)) + ((r194_z % $(192)) - $(128)) + $(rotaryBase)) / $(512)) % $(288)) * $(64)) + (((((r194_z / $(1536)) % $(32)) * $(512)) + (((r194_z / $(192)) % $(8)) * $(64)) + ((r194_z % $(192)) - $(128)) + $(rotaryBase)) % $(64))), dtype=tl.bfloat16))
    r194_value = r194_value.to(tl.bfloat16)
    r194_value = tl.broadcast_to(r194_value, [$(n)])
    tl.store($(port_candidate_vcat_32) + r194_z, r194_value)
  }

private abbrev code (n : Nat) := codeWithBases n 262144 131072

private theorem exact_source  : (code 49152).surfaceBody = slice body 969 5 := by
  rfl

private def form (n headBase rotaryBase : Nat) : PanelPointwise.Form n :=
  ⟨"r194_z","r194_value",⟨"candidate_vcat_32"⟩,PanelPointwise.expression n ((codeWithBases n headBase rotaryBase).surfaceBody.drop 1),by decide⟩

private theorem form_source (n headBase rotaryBase : Nat) : PanelPointwise.code (form n headBase rotaryBase) = (codeWithBases n headBase rotaryBase).surfaceBody := by
  simp [form,PanelPointwise.expression,codeWithBases,ComputeKernel.surfaceBody]
  try rfl

private theorem read (M : Algebra Word) (n headBase rotaryBase : Nat) (s : State Word) :
    evalExpr (model M) (form n headBase rotaryBase).rhs (PanelPointwise.axes (form n headBase rotaryBase) s) =
      some (fun i => PanelQuery.word headBase rotaryBase s i.1.val) := by
  simp [form,PanelPointwise.expression,PanelPointwise.axes,codeWithBases,ComputeKernel.surfaceBody,evalExpr,
    evalOp_unfold,State.setReg,bop,numeric,natLt,numericLt,integralFloorDiv,integralMod,
    Broadcast.leftIndex,Broadcast.rightIndex,Region.cast,PanelQuery.word,PanelQuery.headAddress,PanelQuery.rotaryAddress,
    port_candidate_vmm_1,port_candidate_vcat_5]
  try rfl

private theorem safeRead (M : Algebra Word) (n headBase rotaryBase : Nat) (s : State Word) :
    Safety.safeExpr (model M) limits (PanelPointwise.axes (form n headBase rotaryBase) s) (form n headBase rotaryBase).rhs := by
  simp [form,PanelPointwise.expression,PanelPointwise.axes,codeWithBases,ComputeKernel.surfaceBody,
    Safety.safeExpr,Safety.safeOp.eq_def,Safety.safeAddress,Safety.addressSafe,Safety.safeMask,Safety.maskActive,
    evalOp_unfold,State.setReg,bop,numeric,natLt,numericLt,integralFloorDiv,integralMod,
    Broadcast.leftIndex,Broadcast.rightIndex,Region.cast]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 442368 ≤ limits port_candidate_vmm_1)
    simpa [PanelQuery.headAddress] using PanelQuery.head_bound headBase i.val
  · intro i
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 147456 ≤ limits port_candidate_vcat_5)
    simpa [PanelQuery.rotaryAddress] using PanelQuery.rotary_bound rotaryBase i.val

def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model M) (code n).surfaceBody s = some t} :=
  ⟨PanelPointwise.result (form n 262144 131072) s (fun i => PanelQuery.word 262144 131072 s i.1.val),by
    change run _ (codeWithBases n 262144 131072).surfaceBody s = _
    rw [← form_source]
    exact PanelPointwise.ran M (form n 262144 131072) s _ (read M n 262144 131072 s)⟩

theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 969 5) s (evaluate M 49152 s).val := by
  refine pin ⟨(evaluate M 49152 s).property,?_⟩ exact_source
  change Safety.traceSafeList _ _ (codeWithBases 49152 262144 131072).surfaceBody s
  rw [← form_source]
  exact PanelPointwise.safe M (form 49152 262144 131072) limits s _ (read M 49152 262144 131072 s) (safeRead M 49152 262144 131072 s) (by decide +kernel)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 969 5) s t := ⟨_,evaluate_trace M s⟩
#axiomsClean execute
#axiomsClean evaluate_trace
end At969
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At969
