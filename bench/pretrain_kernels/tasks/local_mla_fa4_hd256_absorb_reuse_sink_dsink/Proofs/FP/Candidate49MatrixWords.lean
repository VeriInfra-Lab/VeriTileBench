import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.MatrixCandidate49

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.AbsorbedQuery
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem injCandidate49 (rows cols : Nat) (group : Nat) (fit : cols≤512) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*131072+ j.1.val*512+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*131072+ r.val*512+c.val=group*131072+ r'.val*512+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

private theorem query_address (group r l : Nat) (groupFit : group < 8) (rowFit : r < 256)
    (laneFit : l < 192) :
    ((((group%8*49152+r*192+l)/192%256)*1536+((group%8*49152+r*192+l)/49152%8)*192+(group%8*49152+r*192+l)%192)/196608%2*262144+((group%8*49152+r*192+l)/192%256)%128*2048+((group%8*49152+r*192+l)/49152%8)*256+(group%8*49152+r*192+l)%192) = r / 128 * 262144 + r % 128 * 2048 + group * 256 + l := by
  rw [Nat.mod_eq_of_lt groupFit]
  have lane : (group * 49152 + r * 192 + l) % 192 = l := by omega
  have row : (group * 49152 + r * 192 + l) / 192 % 256 = r := by omega
  have groupIndex : (group * 49152 + r * 192 + l) / 49152 % 8 = group := by omega
  rw [lane, row, groupIndex]
  have withinRow : group * 192 + l < 1536 := by omega
  have remainderFit : r % 128 * 1536 + group * 192 + l < 196608 := by omega
  have rowBlock : (r * 1536 + group * 192 + l) / 196608 = r / 128 := by omega
  rw [rowBlock, Nat.mod_eq_of_lt (show r / 128 < 2 by omega)]

private theorem weight_address (group l c : Nat) (groupFit : group < 8) (laneFit : l < 192)
    (columnFit : c < 512) :
    ((group%8*98304+l*512+c)/98304%8*229376+(group%8*98304+l*512+c)/512%192*512+(group%8*98304+l*512+c)%512) = group * 229376 + l * 512 + c := by
  omega

theorem wordsCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate49 rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 512)
    (groupFit : group < 8)
    (inputs : MemoryAs s "candidate_vmm_1" 524288
      (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1835008
      (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [rows,cols]) :
    (workCandidate49 rest rows cols s group axes).val.mem "candidate_vbmm"
        (group * 131072 + i.1.val * 512 + i.2.1.val) =
      bf (DotWords.absorbed (decide (i.2.1.val = 0))) := by
  simp only [workCandidate49]
  erw [State.scatter_readback (shape := [rows,cols]) "candidate_vbmm"
    (fun j => group * 131072 + j.1.val * 512 + j.2.1.val) _ _ i (injCandidate49 rows cols group colsFit)]
  try dsimp only
  let r := i.1.val
  let c := i.2.1.val
  have hr : r < 256 := i.1.isLt.trans_le rowsFit
  have hc : c < 512 := i.2.1.isLt.trans_le colsFit
  have lhs (lane : Fin 192) :
      (let l := lane.val; (s.mem "candidate_vmm_1" ((((group%8*49152+r*192+l)/192%256)*1536+((group%8*49152+r*192+l)/49152%8)*192+(group%8*49152+r*192+l)%192)/196608%2*262144+((group%8*49152+r*192+l)/192%256)%128*2048+((group%8*49152+r*192+l)/49152%8)*256+(group%8*49152+r*192+l)%192)).read .bf16) =
        store16 (headLane Bool.true (decide (lane.val = 0))) := by
    dsimp only
    rw [query_address group r lane.val groupFit hr lane.isLt]
    rw [inputs _ (by omega), read_bf]
    rw [show (r / 128 * 262144 + r % 128 * 2048 + group * 256 + lane.val) % 256 = lane.val by omega]
  have rhs (lane : Fin 192) :
      (let l := lane.val; (s.mem "candidate_vto_copy_5" ((group%8*98304+l*512+c)/98304%8*229376+(group%8*98304+l*512+c)/512%192*512+(group%8*98304+l*512+c)%512)).read .bf16) =
        store16 (DotWords.keyWeight (decide (c = 0 ∧ lane.val = 0))) := by
    dsimp only
    rw [weight_address group lane.val c groupFit lane.isLt hc]
    rw [weights _ (by omega), read_bf]
    have select : ((group * 229376 + lane.val * 512 + c) / 512 % 448 = 0 ∧
      (group * 229376 + lane.val * 512 + c) % 512 = 0) ↔ c = 0 ∧ lane.val = 0 := by omega
    by_cases h : c = 0 ∧ lane.val = 0
    · rw [if_pos (select.mpr h), decide_eq_true h]
      rfl
    · rw [if_neg (fun known => h (select.mp known)), decide_eq_false h]
      rfl
  apply DotWords.absorbed_query rest (show 0 < 192 by decide) _ _ _
  · simpa [r,headLane] using lhs (0 : Fin 192)
  · simpa [c] using rhs (0 : Fin 192)
  · intro lane nonzero
    simpa [r,headLane,nonzero] using lhs lane
  · intro lane nonzero
    simpa [c,DotWords.keyWeight,nonzero] using rhs lane

#axiomsClean wordsCandidate49

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.AbsorbedQuery
