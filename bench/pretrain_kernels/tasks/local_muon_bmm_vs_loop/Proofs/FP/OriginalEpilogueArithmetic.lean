import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateEpilogue
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalEpilogueScatter

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic

open VeriTile Triton FP FP.Structural FP.PointwiseScratch
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

theorem localAddress (i : Fin 32768) :
    i.val / 128 % 256 * 128 + i.val % 128 = i.val := by
  have inside := i.isLt
  omega

theorem batchAddress (g : Fin 4) (i : Fin 32768) :
    (g.val * 32768 + i.val) / 32768 % 4 = g.val ∧
    (g.val * 32768 + i.val) % 128 = i.val % 128 ∧
    (g.val * 32768 + i.val) / 128 % 256 = i.val / 128 % 256 := by
  have group := g.isLt
  have inside := i.isLt
  omega

def polynomial : Fin 4 → RegionName
  | 0 => "vaddmm_9"
  | 1 => "vaddmm_19"
  | 2 => "vaddmm_29"
  | 3 => "vaddmm_39"

def decaySource (width : Nat) (stem : String) (g : Fin 4)
    (old output : RegionName) : ComputeKernel :=
  if g.val = 0 then
    muon_register_template ["r21_z" => stem ++ "_z", "r21_value" => stem ++ "_value"]
    (triton {
      r21_z = tl.arange($(width))
      r21_value = (tl.load($(old) + ((((r21_z / $(128)) % $(256)) * $(128)) + (r21_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.9999, tl.bfloat16))
      r21_value = r21_value.to(tl.bfloat16)
      r21_value = tl.broadcast_to(r21_value, [$(width)])
      tl.store($(output) + r21_z, r21_value)
    })
  else
    muon_register_template ["r21_z" => stem ++ "_z", "r21_value" => stem ++ "_value"]
    (triton {
      r21_z = tl.arange($(width))
      r21_value = (tl.load($(old) + ((((r21_z / $(128)) % $(256)) * $(128)) + (r21_z % $(128)) + $(g.val * 32768)), dtype=tl.bfloat16) * tl.cast(0.9999, tl.bfloat16))
      r21_value = r21_value.to(tl.bfloat16)
      r21_value = tl.broadcast_to(r21_value, [$(width)])
      tl.store($(output) + r21_z, r21_value)
    })

theorem decay_exact (g : Fin 4) :
    (decaySource 32768 ("r" ++ toString (g.val * 25 + 21)) g
      (OriginalEpilogueScatter.previous g) (OriginalEpilogueScatter.scaled g)).surfaceBody =
        StageSources.originalStages[g.val * 25 + 21]! := by
  fin_cases g <;> rfl

def decayRun (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old output : RegionName) (s : State Carrier) :
    {t : State Carrier // run M (decaySource width stem g old output).surfaceBody s = some t} := by
  by_cases first : g.val = 0
  · refine ⟨?_, ?_⟩
    swap
    simp [decaySource,first,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
    rfl
  · refine ⟨?_, ?_⟩
    swap
    simp [decaySource,first,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
    rfl

theorem decay_safe (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (widthFits : width ≤ 32768) (oldFits : 131072 ≤ bounds old)
    (outputFits : width ≤ bounds output) :
    Safety.traceSafeList M bounds (decaySource width stem g old output).surfaceBody s := by
  by_cases first : g.val = 0 <;>
    simp [decaySource,first,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,Safety.traceSafeList,
      Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    have group := g.isLt
    have inside := i.isLt.trans_le widthFits
    first
    | exact i.isLt.trans_le outputFits
    | exact Nat.lt_of_lt_of_le (by omega) oldFits

theorem decay_frame (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ width ≤ i) :
    (decayRun M width stem g old output s).val.mem r i = s.mem r i := by
  by_cases first : g.val = 0 <;> simp only [decayRun,first,dite_true,dite_false] <;>
    exact FP.DenseRoundtrip.dense_frame width output _ _ r i outside

#axiomsClean decay_exact
#axiomsClean decay_safe
#axiomsClean decay_frame

def updateSource (width : Nat) (stem : String) (g : Fin 4)
    (old matrix output : RegionName) : ComputeKernel :=
  if g.val = 0 then
    muon_register_template ["r23_z" => stem ++ "_z", "r23_value" => stem ++ "_value"]
    (triton {
      r23_z = tl.arange($(width))
      r23_value = (tl.load($(old) + ((((r23_z / $(128)) % $(256)) * $(128)) + (r23_z % $(128))), dtype=tl.bfloat16) + (tl.load($(matrix) + (((r23_z % $(128)) * $(256)) + ((r23_z / $(128)) % $(256))), dtype=tl.bfloat16) * -0.032))
      r23_value = r23_value.to(tl.bfloat16)
      r23_value = tl.broadcast_to(r23_value, [$(width)])
      tl.store($(output) + r23_z, r23_value)
    })
  else
    muon_register_template ["r23_z" => stem ++ "_z", "r23_value" => stem ++ "_value"]
    (triton {
      r23_z = tl.arange($(width))
      r23_value = (tl.load($(old) + ((((r23_z / $(128)) % $(256)) * $(128)) + (r23_z % $(128)) + $(g.val * 32768)), dtype=tl.bfloat16) + (tl.load($(matrix) + (((r23_z % $(128)) * $(256)) + ((r23_z / $(128)) % $(256))), dtype=tl.bfloat16) * -0.032))
      r23_value = r23_value.to(tl.bfloat16)
      r23_value = tl.broadcast_to(r23_value, [$(width)])
      tl.store($(output) + r23_z, r23_value)
    })

theorem update_exact (g : Fin 4) :
    (updateSource 32768 ("r" ++ toString (g.val * 25 + 23)) g
      (OriginalEpilogueScatter.mixed g) (polynomial g) (OriginalEpilogueScatter.updated g)).surfaceBody =
        StageSources.originalStages[g.val * 25 + 23]! := by
  fin_cases g <;> rfl

def updateRun (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old matrix output : RegionName) (s : State Carrier) :
    {t : State Carrier // run M (updateSource width stem g old matrix output).surfaceBody s = some t} := by
  by_cases first : g.val = 0
  · refine ⟨?_, ?_⟩
    swap
    simp [updateSource,first,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
    rfl
  · refine ⟨?_, ?_⟩
    swap
    simp [updateSource,first,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
    rfl

theorem update_safe (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old matrix output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (widthFits : width ≤ 32768) (oldFits : 131072 ≤ bounds old) (matrixFits : 32768 ≤ bounds matrix)
    (outputFits : width ≤ bounds output) :
    Safety.traceSafeList M bounds (updateSource width stem g old matrix output).surfaceBody s := by
  by_cases first : g.val = 0 <;>
    simp [updateSource,first,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,Safety.traceSafeList,
      Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    have group := g.isLt
    have inside := i.isLt.trans_le widthFits
    first
    | exact i.isLt.trans_le outputFits
    | exact Nat.lt_of_lt_of_le (by omega) matrixFits
    | exact Nat.lt_of_lt_of_le (by omega) oldFits

theorem update_frame (M : Algebra Carrier) (width : Nat) (stem : String) (g : Fin 4)
    (old matrix output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ width ≤ i) :
    (updateRun M width stem g old matrix output s).val.mem r i = s.mem r i := by
  by_cases first : g.val = 0 <;> simp only [updateRun,first,dite_true,dite_false] <;>
    exact FP.DenseRoundtrip.dense_frame width output _ _ r i outside

#axiomsClean update_exact
#axiomsClean update_safe
#axiomsClean update_frame

theorem decay_agrees_at (M : Algebra Carrier) (width fullWidth : Nat) (stem register : String) (g : Fin 4)
    (old output : RegionName) (s t : State Carrier) (i : Fin width)
    (small : width ≤ 32768) (big : fullWidth ≤ 131072)
    (within : g.val * 32768 + i.val < fullWidth)
    (inputs : (s.mem old (g.val * 32768 + i.val)).read .bf16 =
      (t.mem "parameter0" (g.val * 32768 + i.val)).read .bf16) :
    (decayRun M width stem g old output s).val.mem output i.val =
      (CandidateEpilogue.decayRunAt M fullWidth register t).val.mem "candidate_vmul" (g.val * 32768 + i.val) := by
  have localAddr := localAddress ⟨i.val,i.isLt.trans_le small⟩
  have whole := Publish.address ⟨g.val * 32768 + i.val,within.trans_le big⟩
  simp only [CandidateEpilogue.decayRunAt]
  rw [dense_at fullWidth "candidate_vmul" _ _ _ within]
  by_cases first : g.val = 0
  · simp only [decayRun, dif_pos first]
    rw [dense_at width output _ _ _ i.isLt]
    simp only [Fin.val_mk,Prod.fst]
    simp only [Fin.val_mk] at localAddr whole
    rw [localAddr,whole]
    simp only [first,Nat.zero_mul,Nat.zero_add] at inputs ⊢
    rw [inputs]
  · simp only [decayRun, dif_neg first]
    rw [dense_at width output _ _ _ i.isLt]
    simp only [Fin.val_mk,Prod.fst]
    simp only [Fin.val_mk] at localAddr whole
    rw [localAddr,whole,Nat.add_comm i.val,inputs]

theorem update_agrees_at (M : Algebra Carrier) (width fullWidth : Nat) (stem register : String) (g : Fin 4)
    (old matrix output candidateMatrix : RegionName) (s t : State Carrier) (i : Fin width)
    (small : width ≤ 32768) (big : fullWidth ≤ 131072)
    (within : g.val * 32768 + i.val < fullWidth)
    (decay : s.mem old (g.val * 32768 + i.val) = t.mem "candidate_vmul" (g.val * 32768 + i.val))
    (poly : ∀ j < 32768,
      s.mem matrix j = t.mem candidateMatrix (g.val * 32768 + j)) :
    (updateRun M width stem g old matrix output s).val.mem output i.val =
      (CandidateEpilogue.updateRunAt M fullWidth register candidateMatrix t).val.mem "candidate_vadd" (g.val * 32768 + i.val) := by
  have pos := i.isLt.trans_le small
  have localAddr := localAddress ⟨i.val,pos⟩
  have whole := Publish.address ⟨g.val * 32768 + i.val,within.trans_le big⟩
  obtain ⟨group,column,row⟩ := batchAddress g ⟨i.val,pos⟩
  have transposed := poly (i.val % 128 * 256 + i.val / 128 % 256) (by omega)
  simp only [CandidateEpilogue.updateRunAt]
  rw [dense_at fullWidth "candidate_vadd" _ _ _ within]
  by_cases first : g.val = 0
  · simp only [updateRun, dif_pos first]
    rw [dense_at width output _ _ _ i.isLt]
    simp only [Fin.val_mk,Prod.fst]
    simp only [Fin.val_mk] at localAddr whole group column row
    rw [localAddr,whole,group,column,row,Nat.add_assoc]
    simp only [first,Nat.zero_mul,Nat.zero_add] at decay transposed ⊢
    rw [decay,transposed]
  · simp only [updateRun, dif_neg first]
    rw [dense_at width output _ _ _ i.isLt]
    simp only [Fin.val_mk,Prod.fst]
    simp only [Fin.val_mk] at localAddr whole group column row
    rw [localAddr,whole,group,column,row,Nat.add_comm i.val,decay,Nat.add_assoc,transposed]

theorem decay_agrees (M : Algebra Carrier) (width fullWidth : Nat) (stem : String) (g : Fin 4)
    (old output : RegionName) (s t : State Carrier) (i : Fin width)
    (small : width ≤ 32768) (big : fullWidth ≤ 131072)
    (within : g.val * 32768 + i.val < fullWidth)
    (inputs : (s.mem old (g.val * 32768 + i.val)).read .bf16 =
      (t.mem "parameter0" (g.val * 32768 + i.val)).read .bf16) :
    (decayRun M width stem g old output s).val.mem output i.val =
      (CandidateEpilogue.decayRun M fullWidth t).val.mem "candidate_vmul" (g.val * 32768 + i.val) :=
  decay_agrees_at M width fullWidth stem "r20" g old output s t i small big within inputs

theorem update_agrees (M : Algebra Carrier) (width fullWidth : Nat) (stem : String) (g : Fin 4)
    (old matrix output : RegionName) (s t : State Carrier) (i : Fin width)
    (small : width ≤ 32768) (big : fullWidth ≤ 131072)
    (within : g.val * 32768 + i.val < fullWidth)
    (decay : s.mem old (g.val * 32768 + i.val) = t.mem "candidate_vmul" (g.val * 32768 + i.val))
    (poly : ∀ j < 32768,
      s.mem matrix j = t.mem "candidate_vbaddbmm_9" (g.val * 32768 + j)) :
    (updateRun M width stem g old matrix output s).val.mem output i.val =
      (CandidateEpilogue.updateRun M fullWidth t).val.mem "candidate_vadd" (g.val * 32768 + i.val) :=
  update_agrees_at M width fullWidth stem "r21" g old matrix output "candidate_vbaddbmm_9" s t i
    small big within decay poly

#axiomsClean decay_agrees_at
#axiomsClean decay_agrees
#axiomsClean update_agrees_at
#axiomsClean update_agrees


end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic
