import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.MatrixSinkCandidate63

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def outputAddressCandidate63 {rows cols : Nat} (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*32768+ i.1.val*256+i.2.1.val

theorem outputInjectiveCandidate63 (rows cols : Nat) (g : Nat) (fit : cols≤256) :
    Function.Injective (@outputAddressCandidate63 rows cols g) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressCandidate63 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWordsCandidate63 (rest : Algebra Word)  (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate63 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤256)
    (left : FirstHeadRows s "candidate_vto_copy_25" 8 (fun j=>bf (weight16 j))) (right : MemoryAs s "candidate_vbmm_1" 524288 (fun _=>bf plus16))
     (i : TileIndex [rows,cols]) (groupFit : g<8) (queryZero : i.1.val=0) :
    (workCandidate63 rest  rows cols s g axes).val.mem "candidate_vbmm_3" (outputAddressCandidate63 g i)=bf plus16 := by
  simp only [workCandidate63]
  erw [State.scatter_readback "candidate_vbmm_3" (outputAddressCandidate63 g) _ _ i (outputInjectiveCandidate63 rows cols g colsFit)]
  try dsimp only

  have a (l : Fin 128) :
      (s.mem "candidate_vto_copy_25" ((g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128)).read .bf16=store16 (weight16 l) := by
    have lFit := l.isLt
    have loc : (g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128=g*16384+l.val := by rw [queryZero]; omega
    have readWord : s.mem "candidate_vto_copy_25" (g * 16384 + l.val) = bf (weight16 l) :=
      left ⟨g,groupFit⟩ l
    rw [loc,readWord,read_bf]
  have b (l : Fin 128) :
      (s.mem "candidate_vbmm_1" ((g%8*32768+l.val*256+i.2.1.val)/256%128*2048+
        (g%8*32768+l.val*256+i.2.1.val)/32768%8*256+
        (g%8*32768+l.val*256+i.2.1.val)%256)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega), read_bf]
  apply zero_result (projectionRest rest)
  intro l
  dsimp only
  rw [a l,b l]
  exact probability_zero_product l

#axiomsClean outputWordsCandidate63
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
