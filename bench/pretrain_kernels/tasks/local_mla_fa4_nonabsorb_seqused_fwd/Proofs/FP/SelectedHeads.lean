import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At811
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At816
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At826
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At803
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.SelectedHeads
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp headLane read_bf model)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

structure FirstHeads (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : ∀ g : Fin 8, s.mem r (g.val * 192) = bf (headLane side Bool.true)
  later : ∀ (g : Fin 8) (j : Fin 192), j.val ≠ 0 →
    ∃ sign, s.mem r (g.val * 192 + j.val) = bf (FP.Value.zero .bf16 sign)

structure Packed (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : ∀ g : Fin 8, s.mem r (g.val * 6144) = fp (FP.cast .fp32 .ieeeValue (headLane side Bool.true))
  later : ∀ (g : Fin 8) (j : Fin 192), j.val ≠ 0 →
    ∃ sign, s.mem r (g.val * 6144 + j.val) = fp (FP.Value.zero .fp32 sign)

private theorem output_index (g : Fin 8) (j : Fin 192) :
    let i := g.val * 6144 + j.val
    i / 192 % 32 * 1536 + i / 6144 % 8 * 192 + i % 192 = g.val * 192 + j.val := by
  have gh := g.isLt
  have jh := j.isLt
  dsimp
  omega

namespace Query
open PanelSafety.Pointwise.At811.At811 (evaluate)
private theorem select_head (M : Algebra Word) (s : State Word) (len : Nat) (fit : 1536 ≤ len)
    (g : Fin 8) (j : Fin 192) (active : j.val < 128) (data : FP.NonAbsorbWideScore.MemoryAs s "candidate_vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))) :
    (evaluate M len s).val.mem "candidate_vcat_26" (g.val * 192 + j.val) = bf (headLane Bool.true (decide (j.val = 0))) := by
  have hg := g.isLt
  have hj := j.isLt
  let off := g.val * 192 + j.val
  have row : off / 1536 = 0 := by dsimp [off]; omega
  have head : off / 192 % 8 = g.val := by dsimp [off]; omega
  have lane : off % 192 = j.val := by dsimp [off]; omega
  change (evaluate M len s).val.mem "candidate_vcat_26" off = _
  rw [PanelSafety.Pointwise.At811.At811.readback M len s off (by dsimp [off]; omega)]
  simp [PanelQuery.word,PanelQuery.headAddress,row,head,lane,active]
  have pos : (g.val * 128 + j.val + 196608) / 1024 % 288 * 1536 + (g.val * 128 + j.val + 196608) / 128 % 8 * 192 + (g.val * 128 + j.val + 196608) % 128 = 294912 + g.val * 192 + j.val := by omega
  change Cell.mk .bf16 ((model M).cast none .bf16 .bf16 ((s.mem "candidate_vmm_1" ((g.val * 128 + j.val + 196608) / 1024 % 288 * 1536 + (g.val * 128 + j.val + 196608) / 128 % 8 * 192 + (g.val * 128 + j.val + 196608) % 128)).read .bf16)) = _
  rw [pos,data _ (by omega),read_bf]
  have index : (294912 + g.val * 192 + j.val) % 192 = j.val := by omega
  rw [index]
  by_cases first : j = 0
  · subst j; rfl
  · have nonzero : j.val ≠ 0 := fun h => first (Fin.ext h)
    simp [first,nonzero,headLane,bf] <;> rfl

private theorem select_rotary (M : Algebra Word) (s : State Word) (len : Nat) (fit : 1536 ≤ len)
    (g : Fin 8) (j : Fin 192) (masked : 128 ≤ j.val) (data : ZeroMemory s "candidate_vcat_5" 147456) :
    ∃ sign, (evaluate M len s).val.mem "candidate_vcat_26" (g.val * 192 + j.val) = bf (FP.Value.zero .bf16 sign) := by
  have hg := g.isLt
  have hj := j.isLt
  let off := g.val * 192 + j.val
  have row : off / 1536 = 0 := by dsimp [off]; omega
  have head : off / 192 % 8 = g.val := by dsimp [off]; omega
  have lane : off % 192 = j.val := by dsimp [off]; omega
  obtain ⟨sign,word⟩ := data (g.val * 18432 + 12288 + (j.val - 128)) (by omega) 
  refine ⟨sign,?_⟩
  change (evaluate M len s).val.mem "candidate_vcat_26" off = _
  rw [PanelSafety.Pointwise.At811.At811.readback M len s off (by dsimp [off]; omega)]
  simp [PanelQuery.word,PanelQuery.rotaryAddress,row,head,lane,Nat.not_lt.mpr masked]
  have pos : (g.val * 64 + (j.val - 128) + 98304) / 64 % 8 * 18432 + (g.val * 64 + (j.val - 128) + 98304) / 512 % 288 * 64 + (g.val * 64 + (j.val - 128) + 98304) % 64 = g.val * 18432 + 12288 + (j.val - 128) := by omega
  change Cell.mk .bf16 ((model M).cast none .bf16 .bf16 ((s.mem "candidate_vcat_5" ((g.val * 64 + (j.val - 128) + 98304) / 64 % 8 * 18432 + (g.val * 64 + (j.val - 128) + 98304) / 512 % 288 * 64 + (g.val * 64 + (j.val - 128) + 98304) % 64)).read .bf16)) = _
  rw [pos,word,read_bf]
  cases sign <;> rfl

private theorem heads_sized (M : Algebra Word) (s : State Word) (len : Nat) (sized : 1536 ≤ len) (data : FP.NonAbsorbWideScore.MemoryAs s "candidate_vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))) (zeros : ZeroMemory s "candidate_vcat_5" 147456) :
    FirstHeads (evaluate M len s).val "candidate_vcat_26" Bool.true := by
  constructor
  · intro g
    simpa only [Fin.val_zero,Nat.add_zero,decide_true] using select_head M s len sized g 0 (by decide) data
  · intro g j later
    by_cases low : j.val < 128
    · refine ⟨Bool.false,?_⟩
      simpa only [decide_eq_false later,headLane,Bool.false_eq_true,if_false] using select_head M s len sized g j low data
    · exact select_rotary M s len sized g j (by omega) zeros

theorem heads (M : Algebra Word) (s : State Word) (data : FP.NonAbsorbWideScore.MemoryAs s "candidate_vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))) (zeros : ZeroMemory s "candidate_vcat_5" 147456) :
    FirstHeads (evaluate M 49152 s).val "candidate_vcat_26" Bool.true :=
  heads_sized M s _ (by decide) data zeros

private theorem loaded (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 49152 ≤ rows)
    (g : Fin 8) (j : Fin 192) (w : FP.Value .bf16)
    (input : s.mem "candidate_vcat_26" (g.val * 192 + j.val) = bf w) :
    (PanelSafety.Pointwise.At821.At821.evaluate M rows s).val.mem "candidate_vto_copy_40" (g.val * 6144 + j.val) = fp (FP.cast .fp32 .ieeeValue w) := by
  have gh := g.isLt
  have jh := j.isLt
  simp only [PanelSafety.Pointwise.At821.At821.evaluate]
  erw [dense_at rows "candidate_vto_copy_40" _ _ (g.val * 6144 + j.val) (by omega)]
  change Cell.mk .real ((model M).cast (some .fp32) .bf16 .real
    ((s.mem "candidate_vcat_26" ((g.val * 6144 + j.val) / 192 % 32 * 1536 +
      (g.val * 6144 + j.val) / 6144 % 8 * 192 + (g.val * 6144 + j.val) % 192)).read .bf16)) = _
  rw [output_index g j,input,read_bf]
  rfl

theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 49152 ≤ rows)
    (input : FirstHeads s "candidate_vcat_26" Bool.true) :
    Packed (PanelSafety.Pointwise.At821.At821.evaluate M rows s).val "candidate_vto_copy_40" Bool.true := by
  constructor
  · intro g
    simpa only [Fin.val_zero, Nat.add_zero] using
      loaded M rows s fit g 0 (headLane Bool.true Bool.true) (by simpa only [Nat.add_zero] using input.first g)
  · intro g j other
    obtain ⟨sign, h⟩ := input.later g j other
    have widened := loaded M rows s fit g j _ h
    obtain ⟨w, hw⟩ := ZeroWords.widen (show ZeroWords.IsZero (FP.Value.zero .bf16 sign) from ⟨sign,rfl⟩)
    exact ⟨w, widened.trans (congrArg fp hw)⟩

#axiomsClean heads
#axiomsClean readback
end Query

namespace Key
open PanelSafety.Pointwise.At816.At816 (evaluate)
private theorem select_head (M : Algebra Word) (s : State Word) (len : Nat) (fit : 1536 ≤ len)
    (g : Fin 8) (j : Fin 192) (active : j.val < 128) (data : FP.NonAbsorbWideScore.MemoryAs s "candidate_vbmm_24" 98304 (fun i => bf (PanelSafety.Matrix.At803.At803.word (i % 1024)))) :
    (evaluate M len s).val.mem "candidate_vcat_27" (g.val * 192 + j.val) = bf (headLane Bool.false (decide (j.val = 0))) := by
  have hg := g.isLt
  have hj := j.isLt
  let off := g.val * 192 + j.val
  have row : off / 1536 = 0 := by dsimp [off]; omega
  have head : off / 192 % 8 = g.val := by dsimp [off]; omega
  have lane : off % 192 = j.val := by dsimp [off]; omega
  change (evaluate M len s).val.mem "candidate_vcat_27" off = _
  simp only [evaluate]
  erw [dense_at len "candidate_vcat_27" _ _ off (by dsimp [off]; omega)]
  simp [bop,numeric,numericLt,natLt,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    ofFloat,toFloat,row,head,lane,active]
  have pos : (g.val * 128 + j.val) / 1024 % 96 * 1024 + (g.val * 128 + j.val) / 128 % 8 * 128 + j.val % 128 = g.val * 128 + j.val := by omega
  change Cell.mk .bf16 ((model M).cast none .bf16 .bf16 ((s.mem "candidate_vbmm_24" ((g.val * 128 + j.val) / 1024 % 96 * 1024 + (g.val * 128 + j.val) / 128 % 8 * 128 + j.val % 128)).read .bf16)) = _
  rw [pos,data _ (by omega),read_bf]
  have index : (g.val * 128 + j.val) % 1024 % 128 = j.val := by omega
  unfold PanelSafety.Matrix.At803.At803.word; rw [index]
  by_cases first : j = 0
  · subst j; rfl
  · have nonzero : j.val ≠ 0 := fun h => first (Fin.ext h)
    simp [first,nonzero,headLane,bf] <;> rfl

private theorem select_rotary (M : Algebra Word) (s : State Word) (len : Nat) (fit : 1536 ≤ len)
    (g : Fin 8) (j : Fin 192) (masked : 128 ≤ j.val) (data : local_mla_fa4_absorb_seqused_fwd.CandidatePackedKey.Rotary s) :
    ∃ sign, (evaluate M len s).val.mem "candidate_vcat_27" (g.val * 192 + j.val) = bf (FP.Value.zero .bf16 sign) := by
  have hg := g.isLt
  have hj := j.isLt
  let off := g.val * 192 + j.val
  have row : off / 1536 = 0 := by dsimp [off]; omega
  have head : off / 192 % 8 = g.val := by dsimp [off]; omega
  have lane : off % 192 = j.val := by dsimp [off]; omega
  obtain ⟨sign,word⟩ := data (110592 + 512 + (j.val - 128)) (by omega) (by omega)
  refine ⟨sign,?_⟩
  change (evaluate M len s).val.mem "candidate_vcat_27" off = _
  simp only [evaluate]
  erw [dense_at len "candidate_vcat_27" _ _ off (by dsimp [off]; omega)]
  simp [bop,numeric,numericLt,natLt,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    ofFloat,toFloat,row,head,lane,Nat.not_lt.mpr masked]
  have pos : ((j.val - 128) + 512) % 576 + 110592 = 110592 + 512 + (j.val - 128) := by omega
  change Cell.mk .bf16 ((model M).cast none .bf16 .bf16 ((s.mem "candidate_vcat_7" (((j.val - 128) + 512) % 576 + 110592)).read .bf16)) = _
  rw [pos,word,read_bf]
  cases sign <;> rfl

private theorem heads_sized (M : Algebra Word) (s : State Word) (len : Nat) (sized : 1536 ≤ len) (data : FP.NonAbsorbWideScore.MemoryAs s "candidate_vbmm_24" 98304 (fun i => bf (PanelSafety.Matrix.At803.At803.word (i % 1024)))) (zeros : local_mla_fa4_absorb_seqused_fwd.CandidatePackedKey.Rotary s) :
    FirstHeads (evaluate M len s).val "candidate_vcat_27" Bool.false := by
  constructor
  · intro g
    simpa only [Fin.val_zero,Nat.add_zero,decide_true] using select_head M s len sized g 0 (by decide) data
  · intro g j later
    by_cases low : j.val < 128
    · refine ⟨Bool.false,?_⟩
      simpa only [decide_eq_false later,headLane,Bool.false_eq_true,if_false] using select_head M s len sized g j low data
    · exact select_rotary M s len sized g j (by omega) zeros

theorem heads (M : Algebra Word) (s : State Word) (data : FP.NonAbsorbWideScore.MemoryAs s "candidate_vbmm_24" 98304 (fun i => bf (PanelSafety.Matrix.At803.At803.word (i % 1024)))) (zeros : local_mla_fa4_absorb_seqused_fwd.CandidatePackedKey.Rotary s) :
    FirstHeads (evaluate M 147456 s).val "candidate_vcat_27" Bool.false :=
  heads_sized M s _ (by decide) data zeros

private theorem loaded (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 49152 ≤ rows)
    (g : Fin 8) (j : Fin 192) (w : FP.Value .bf16)
    (input : s.mem "candidate_vcat_27" (g.val * 192 + j.val) = bf w) :
    (PanelSafety.Pointwise.At826.At826.evaluate M rows s).val.mem "candidate_vto_copy_41" (g.val * 6144 + j.val) = fp (FP.cast .fp32 .ieeeValue w) := by
  have gh := g.isLt
  have jh := j.isLt
  simp only [PanelSafety.Pointwise.At826.At826.evaluate]
  erw [dense_at rows "candidate_vto_copy_41" _ _ (g.val * 6144 + j.val) (by omega)]
  change Cell.mk .real ((model M).cast (some .fp32) .bf16 .real
    ((s.mem "candidate_vcat_27" ((g.val * 6144 + j.val) / 192 % 32 * 1536 +
      (g.val * 6144 + j.val) / 6144 % 8 * 192 + (g.val * 6144 + j.val) % 192)).read .bf16)) = _
  rw [output_index g j,input,read_bf]
  rfl

theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 49152 ≤ rows)
    (input : FirstHeads s "candidate_vcat_27" Bool.false) :
    Packed (PanelSafety.Pointwise.At826.At826.evaluate M rows s).val "candidate_vto_copy_41" Bool.false := by
  constructor
  · intro g
    simpa only [Fin.val_zero, Nat.add_zero] using
      loaded M rows s fit g 0 (headLane Bool.false Bool.true) (by simpa only [Nat.add_zero] using input.first g)
  · intro g j other
    obtain ⟨sign, h⟩ := input.later g j other
    have widened := loaded M rows s fit g j _ h
    obtain ⟨w, hw⟩ := ZeroWords.widen (show ZeroWords.IsZero (FP.Value.zero .bf16 sign) from ⟨sign,rfl⟩)
    exact ⟨w, widened.trans (congrArg fp hw)⟩

#axiomsClean heads
#axiomsClean readback
end Key
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.SelectedHeads
