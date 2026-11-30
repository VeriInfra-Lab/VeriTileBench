import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.CandidateWrite.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At1040
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At1045
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.OutputGather
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.Writeback
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.SelectedOutput
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model MemoryAs read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionSource (machine)
open local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords (base)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
private abbrev body := Kernels.candidate.surfaceBody

open PanelSafety.Pointwise.At1040.At1040 (evaluate)
open PanelSafety.Matrix.At1045.At1045 (JoinedHeads)

def SelectedPanel (s : State Word) : Prop :=
  ∀ (g : Fin 8) (lane : Fin 128), s.mem "candidate_vcat_28" (g.val * 128 + lane.val) = bf plus16

private theorem joined (rest : Algebra Word) (s : State Word) (n : Nat) (live : 197632 ≤ n) (data : SelectedPanel s) :
    JoinedHeads (evaluate (base rest) n s).val := by
  intro i
  have hi := i.isLt
  let g : Fin 8 := ⟨i.val / 128 % 8, Nat.mod_lt _ (by decide)⟩
  let k : Fin 128 := ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩
  have row : (196608 + i.val) / 1024 % 288 = 192 := by omega
  have head : (196608 + i.val) / 128 % 8 = g.val := by dsimp [g]; omega
  have lane : (196608 + i.val) % 128 = k.val := by dsimp [k]; omega
  simp only [evaluate]
  erw [dense_at n "candidate_vcat_35" _ _ (196608 + i.val) (by omega)]
  simp [bop, numeric, numericLt, natLt, natLe, numericEq, Broadcast.leftIndex, Broadcast.rightIndex,
    integralMod, integralFloorDiv, ofFloat, toFloat, row, head, lane]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16 ((s.mem "candidate_vcat_28" (g.val * 128 + k.val)).read .bf16)) = _
  rw [data g k,read_bf]
  rfl

theorem project (rest : Algebra Word) (s : State Word) (heads : SelectedPanel s)
    (weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) bounds (slice body 1040 13) s t ∧ t.mem "candidate_vmm_3" 98304 = bf plus16 := by
  let t := (evaluate (base rest) 294912 s).val
  have run := PanelSafety.Pointwise.At1040.At1040.evaluate_trace (base rest) s
  obtain ⟨u,dot,zero⟩ := PanelSafety.Matrix.At1045.At1045.execute_zero (base rest) t
    (joined rest s 294912 (by decide) heads) (keep run (by decide +kernel) weights)
  exact ⟨u,pin (run.concat dot) (by rfl),zero⟩

theorem write (rest : Algebra Word) (s : State Word)
    (index : s.mem "candidate_vcat_4" 64 = Cell.mk .int 192) (value : s.mem "candidate_vmm_3" 98304 = bf plus16) :
    ∃ t, Trace (machine rest) bounds (slice body 1053 9) s t ∧ t.mem "out" 32768 = bf plus16 := by
  let m := base rest
  let names := CandidateWrite.names
  let u := relabel names.symm s
  have idx : u.mem "vcat_4" 64 = Cell.mk .int 192 := by
    change s.mem (names.regions "vcat_4") 64 = _
    rw [show names.regions "vcat_4" = "candidate_vcat_4" by decide +kernel,index]
  have v : u.mem "vmm_4" 98304 = bf plus16 := by
    change s.mem (names.regions "vmm_4") 98304 = _
    rw [show names.regions "vmm_4" = "candidate_vmm_3" by decide +kernel,value]
  let h := local_mla_fa4_absorb_seqused_fwd.OutputGather.evaluate m 49152 "vcat_4" "vmm_4" "vindex_2" u
  have gather : Trace (machine rest) CandidateWrite.former (slice CandidateWrite.donorBody 427 5) u h.val :=
    pin ⟨h.property,local_mla_fa4_absorb_seqused_fwd.OutputGather.safe m 49152 _ _ _ u _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ local_mla_fa4_absorb_seqused_fwd.OutputGather.source
  have word := local_mla_fa4_absorb_seqused_fwd.OutputGather.selected m u "vcat_4" "vmm_4" "vindex_2" plus16 idx v
  let tt := local_mla_fa4_absorb_seqused_fwd.Writeback.OutputStore.evaluate m 49152 h.val
  have store : Trace (machine rest) CandidateWrite.former (slice CandidateWrite.donorBody 432 4) h.val tt.val :=
    pin ⟨tt.property,local_mla_fa4_absorb_seqused_fwd.Writeback.OutputStore.safe m 49152 h.val _ (by decide +kernel) (by decide) (by decide +kernel)⟩ local_mla_fa4_absorb_seqused_fwd.Writeback.OutputStore.source
  have z := local_mla_fa4_absorb_seqused_fwd.Writeback.OutputStore.selected m h.val plus16 word
  have observed := relabel_mem names tt.val "out" 32768
  rw [show names.regions "out" = "out" by decide +kernel] at observed
  exact ⟨_,CandidateWrite.Block.transport (machine rest) s tt.val (pin (gather.concat store) (by rfl)),observed.trans z⟩

#axiomsClean project
#axiomsClean write

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.SelectedOutput
