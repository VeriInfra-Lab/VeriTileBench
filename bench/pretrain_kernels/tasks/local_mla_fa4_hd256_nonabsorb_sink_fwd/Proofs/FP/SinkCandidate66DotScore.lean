import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkMatrixCandidate66

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def addressedCandidate66 {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*128+i.2.1.val

theorem injCandidate66 (rows cols stride group : Nat) (fit : cols≤128) :
    Function.Injective (@addressedCandidate66 rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold addressedCandidate66 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem planeModuloCandidate66 (b c : Nat) (l : Nat) (fit : l<256) :
    (b*32768+c*256 + l)%256=l := by omega

theorem wordsCandidate66 (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate66 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : MemoryAs s "candidate_vto_copy_26" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))))
    (right : MemoryAs s "candidate_vto_copy_27" 262144 (fun a=>fp (headLane32 Bool.false (decide (a%256=0)))))
    (fixed_n0 : n0=32768) (i : TileIndex [rows,cols]) :
    (workCandidate66 rest n0 n1 rows cols s group axes).val.mem "candidate_vbmm_4" (addressedCandidate66 n1 group i)=fp scoreWord := by
  simp only [workCandidate66]
  erw [State.scatter_readback "candidate_vbmm_4" (addressedCandidate66 n1 group) _ _ i (injCandidate66 rows cols n1 group colsFit)]
  try dsimp only
  simp only [fixed_n0,canonical_fp32_load]
  have lhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_26" ((group%8*32768+i.1.val*256+l.val)/32768%8*32768+(group%8*32768+i.1.val*256+l.val)/256%128*256+(group%8*32768+i.1.val*256+l.val)%256)).read .real = store32 (headLane32 Bool.true (decide (l.val=0))) := by
    let p := group%8*32768+i.1.val*256+l.val
    have r := i.1.isLt
    have lane := l.isLt
    have address : p/32768%8*32768+p/256%128*256+p%256<262144 := by omega
    change (s.mem "candidate_vto_copy_26" (p/32768%8*32768+p/256%128*256+p%256)).read .real=_
    rw [left _ address,read_fp]
    have atLane : (p/32768%8*32768+p/256%128*256+p%256)%256=l.val := by
      have same : p%256=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate66 _ _ l.val lane
    rw [atLane]
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_27" ((group%8*32768+l.val*128+i.2.1.val)/32768%8*32768+(group%8*32768+l.val*128+i.2.1.val)%128*256+(group%8*32768+l.val*128+i.2.1.val)/128%256)).read .real = store32 (headLane32 Bool.false (decide (l.val=0))) := by
    let p := group%8*32768+l.val*128+i.2.1.val
    have c := i.2.1.isLt
    have lane := l.isLt
    have address : p/32768%8*32768+p%128*256+p/128%256<262144 := by omega
    change (s.mem "candidate_vto_copy_27" (p/32768%8*32768+p%128*256+p/128%256)).read .real=_
    rw [right _ address,read_fp]
    have atLane : (p/32768%8*32768+p%128*256+p/128%256)%256=l.val := by
      have same : p/128%256=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate66 _ _ l.val lane
    rw [atLane]
  apply score_fp32 (projectionRest rest) (show 0 < 256 by decide)
  · intro l
    simpa only using lhs l
  · intro l
    simpa only using rhs l

#axiomsClean wordsCandidate66
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
