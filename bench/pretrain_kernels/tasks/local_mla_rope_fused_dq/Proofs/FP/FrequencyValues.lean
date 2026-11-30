import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Frequency0
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Frequency1
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Frequency2
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Frequency3
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Frequency4
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PowerCertificate
import VeriTile.Triton.Random.Proofs.RoundDyadic
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model castPosition int_position phaseBase)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 5000000

def literalProfile (rest : Algebra Word) : Algebra Word := by
  classical
  exact {rest with literal := fun p dt r =>
    if r=1 then castPosition 1
    else if r=8 then castPosition 8
    else if r=1.25 then store32 (FP.Value.ofBits .fp32 0x3fa00000)
    else if r=10000 then castPosition 10000
    else rest.literal p dt r}

def powerIndex (i : Fin 4) : Fin 64 := ⟨i.val*16,by have h:=i.isLt; omega⟩

def exponentWord (i : Fin 4) : Word :=
  FP.RopeLayout.Forward.exponentWord (powerIndex i)

theorem exact_exponent (i : Fin 4) :
    store32 (FP.div .ieeeValue (castPosition (i.val*2)).f32 (castPosition 8).f32)=exponentWord i := by
  fin_cases i <;> exact congrArg store32 (by decide +kernel)

def powerWord (i : Fin 4) : Word :=
  store32 (FP.Value.ofBits .fp32 (FP.RopeLayout.Forward.powerWords[(powerIndex i).val]))

theorem power_at_source_exponent (rest : Algebra Word) (i : Fin 4) :
    (FP.RopeLayout.Forward.powerRest rest).binary (some .fp32) .real .pow (castPosition 10000) (exponentWord i)=powerWord i :=
  FP.RopeLayout.Forward.powerRest_on_exponents rest (powerIndex i)

theorem frequency_positive (i : Fin 4) :
    FP.RopeLayout.Forward.positiveFinite (FP.RopeLayout.Forward.trueFrequency (powerWord i)) :=
  FP.RopeLayout.Forward.table_frequency_positive (powerIndex i)

theorem original_frequency0_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal0 rest rows s).val.mem "vto_copy" i.val = Cell.mk .real (castPosition (i.val*2)) := by
  simp only [runOriginal0]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ i.isLt]
  simp [int_position,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    model,graphModel,graphScalar,phaseBase,castPosition]

theorem original_frequency1_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal1 (literalProfile rest) rows s).val.mem "vdiv" i.val = Cell.mk .real
      (store32 (FP.div .ieeeValue ((s.mem "vto_copy" i.val).read .real).f32 (castPosition 8).f32)) := by
  simp only [runOriginal1]
  rw [PointwiseScratch.dense_at rows "vdiv" _ _ _ i.isLt]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,literalProfile]
  all_goals norm_num

theorem original_frequency2_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal2 (literalProfile rest) rows s).val.mem "vpow_1" i.val = Cell.mk .real
      (rest.binary (some .fp32) .real .pow (castPosition 10000) ((s.mem "vdiv" i.val).read .real)) := by
  simp only [runOriginal2]
  rw [PointwiseScratch.dense_at rows "vpow_1" _ _ _ i.isLt]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,literalProfile]
  all_goals norm_num

theorem original_frequency3_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal3 (literalProfile rest) rows s).val.mem "vreciprocal" i.val = Cell.mk .real
      (store32 (FP.div .ieeeValue (castPosition 1).f32 ((s.mem "vpow_1" i.val).read .real).f32)) := by
  simp only [runOriginal3]
  rw [PointwiseScratch.dense_at rows "vreciprocal" _ _ _ i.isLt]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,literalProfile]
  all_goals norm_num

theorem original_frequency4_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal4 (literalProfile rest) rows s).val.mem "vmul" i.val = Cell.mk .real
      (store32 (FP.mul .ieeeValue ((s.mem "vreciprocal" i.val).read .real).f32 (castPosition 1).f32)) := by
  simp only [runOriginal4]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ i.isLt]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,literalProfile]
  all_goals norm_num

#axiomsClean exact_exponent
#axiomsClean power_at_source_exponent
#axiomsClean frequency_positive
#axiomsClean original_frequency0_at
#axiomsClean original_frequency1_at
#axiomsClean original_frequency2_at
#axiomsClean original_frequency3_at
#axiomsClean original_frequency4_at
end
end VeriTile.Triton.FP.MLARotary.Prefix
