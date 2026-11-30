import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkMatrixOriginal54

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

def addressedOriginal54 {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*128+i.2.1.val

theorem injOriginal54 (rows cols stride group : Nat) (fit : cols≤128) :
    Function.Injective (@addressedOriginal54 rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold addressedOriginal54 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem planeModuloOriginal54 (a b c : Nat) (l : Nat) (fit : l<256) :
    (a*262144+b*32768+c*256 + l)%256=l := by omega

theorem wordsOriginal54 (rest : Algebra Word) (n0 n1 n2 : Nat) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesOriginal54 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : MemoryAs s "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (right : MemoryAs s "vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (fixed_n0 : n0=32768) (fixed_n1 : n1=262144) (i : TileIndex [rows,cols]) :
    (workOriginal54 rest n0 n1 n2 rows cols s group axes).val.mem "vbmm" (addressedOriginal54 n2 group i)=bf positiveInf16 := by
  simp only [workOriginal54]
  erw [State.scatter_readback "vbmm" (addressedOriginal54 n2 group) _ _ i (injOriginal54 rows cols n2 group colsFit)]
  try dsimp only
  simp only [fixed_n0,fixed_n1,canonical_fp32_load]
  have lhs (l : Fin 256) :
      (s.mem "vcat_2" ((group%16*32768+i.1.val*256+l.val)/262144%2*262144+(group%16*32768+i.1.val*256+l.val)/32768%8*32768+(group%16*32768+i.1.val*256+l.val)/256%128*256+(group%16*32768+i.1.val*256+l.val)%256)).read .bf16 = store16 (headLane Bool.true (decide (l.val=0))) := by
    let p := group%16*32768+i.1.val*256+l.val
    have r := i.1.isLt
    have lane := l.isLt
    have address : p/262144%2*262144+p/32768%8*32768+p/256%128*256+p%256<524288 := by omega
    change (s.mem "vcat_2" (p/262144%2*262144+p/32768%8*32768+p/256%128*256+p%256)).read .bf16=_
    rw [left _ address,read_bf]
    have atLane : (p/262144%2*262144+p/32768%8*32768+p/256%128*256+p%256)%256=l.val := by
      have same : p%256=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloOriginal54 _ _ _ l.val lane
    rw [atLane]
  have rhs (l : Fin 256) :
      (s.mem "vcat_3" ((group%16*32768+l.val*128+i.2.1.val)/262144%2*262144+(group%16*32768+l.val*128+i.2.1.val)/32768%8*32768+(group%16*32768+l.val*128+i.2.1.val)%128*256+(group%16*32768+l.val*128+i.2.1.val)/128%256)).read .bf16 = store16 (headLane Bool.false (decide (l.val=0))) := by
    let p := group%16*32768+l.val*128+i.2.1.val
    have c := i.2.1.isLt
    have lane := l.isLt
    have address : p/262144%2*262144+p/32768%8*32768+p%128*256+p/128%256<524288 := by omega
    change (s.mem "vcat_3" (p/262144%2*262144+p/32768%8*32768+p%128*256+p/128%256)).read .bf16=_
    rw [right _ address,read_bf]
    have atLane : (p/262144%2*262144+p/32768%8*32768+p%128*256+p/128%256)%256=l.val := by
      have same : p/128%256=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloOriginal54 _ _ _ l.val lane
    rw [atLane]
  apply score_bf16 (projectionRest rest) (show 0 < 256 by decide)
  · intro l
    simpa only using lhs l
  · intro l
    simpa only using rhs l

#axiomsClean wordsOriginal54
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
