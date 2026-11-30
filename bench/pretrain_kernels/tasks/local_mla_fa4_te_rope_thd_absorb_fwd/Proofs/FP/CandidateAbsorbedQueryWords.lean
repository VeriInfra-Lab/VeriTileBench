import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAbsorbedQueryCode

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAbsorbedQuery
open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem address_injective (rows cols : Nat) (group : Nat) (fit : cols≤512) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*65536+ j.1.val*512+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*65536+ r.val*512+c.val=group*65536+ r'.val*512+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

private theorem query_address (group r l : Nat) (groupFit : group < 8) (rowFit : r < 128)
    (laneFit : l < 128) :
    ((group % 8 * 16384 + r * 128 + l) / 128 % 128 * 1536 +
        (group % 8 * 16384 + r * 128 + l) / 16384 % 8 * 192 +
        (group % 8 * 16384 + r * 128 + l) % 128) = r * 1536 + group * 192 + l := by
  omega

private theorem weight_address (group l c : Nat) (groupFit : group < 8) (laneFit : l < 128)
    (columnFit : c < 512) :
    ((group%8*65536+l*512+c)/65536%8*131072+(group%8*65536+l*512+c)/512%128*512+(group%8*65536+l*512+c)%512) = group * 131072 + l * 512 + c := by
  omega

theorem word_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 512)
    (groupFit : group < 8)
    (inputs : MemoryAs s "candidate_vmm_1" 196608
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [rows,cols]) :
    (group_run rest rows cols s group axes).val.mem "candidate_vbmm_2"
        (group * 65536 + i.1.val * 512 + i.2.1.val) =
      bf (DotWords.absorbed (decide (i.2.1.val = 0))) := by
  simp only [group_run]
  erw [State.scatter_readback (shape := [rows,cols]) "candidate_vbmm_2"
    (fun j => group * 65536 + j.1.val * 512 + j.2.1.val) _ _ i (address_injective rows cols group colsFit)]
  try dsimp only
  let r := i.1.val
  let c := i.2.1.val
  have hr : r < 128 := i.1.isLt.trans_le rowsFit
  have hc : c < 512 := i.2.1.isLt.trans_le colsFit
  have lhs (lane : Fin 128) :
      (let l := lane.val
       let a := group % 8 * 16384 + r * 128 + l
       (s.mem "candidate_vmm_1" (a / 128 % 128 * 1536 + a / 16384 % 8 * 192 + a % 128)).read .bf16) =
        store16 (headLane Bool.true (decide (lane.val = 0))) := by
    dsimp only
    rw [query_address group r lane.val groupFit hr lane.isLt]
    rw [inputs _ (by omega), read_bf]
    rw [show (r * 1536 + group * 192 + lane.val) % 192 = lane.val by omega]
  have rhs (lane : Fin 128) :
      (let l := lane.val; (s.mem "candidate_vto_copy_5" ((group%8*65536+l*512+c)/65536%8*131072+(group%8*65536+l*512+c)/512%128*512+(group%8*65536+l*512+c)%512)).read .bf16) =
        store16 (DotWords.keyWeight (decide (c = 0 ∧ lane.val = 0))) := by
    dsimp only
    rw [weight_address group lane.val c groupFit lane.isLt hc]
    rw [weights _ (by omega), read_bf]
    have select : ((group * 131072 + lane.val * 512 + c) / 512 % 256 = 0 ∧
      (group * 131072 + lane.val * 512 + c) % 512 = 0) ↔ c = 0 ∧ lane.val = 0 := by omega
    by_cases h : c = 0 ∧ lane.val = 0
    · rw [if_pos (select.mpr h), decide_eq_true h]
      rfl
    · rw [if_neg (fun known => h (select.mp known)), decide_eq_false h]
      rfl
  apply DotWords.absorbed_query rest (show 0 < 128 by decide) _ _ _
  · simpa [r,headLane] using lhs (0 : Fin 128)
  · simpa [c] using rhs (0 : Fin 128)
  · intro lane nonzero
    simpa [r,headLane,nonzero] using lhs lane
  · intro lane nonzero
    simpa [c,DotWords.keyWeight,nonzero] using rhs lane

#axiomsClean word_at

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAbsorbedQuery
