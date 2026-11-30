import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.MatrixSinkCandidate76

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

def outputAddressCandidate76 {rows cols : Nat}  (i : TileIndex [rows,cols]) : Nat :=
   i.1.val*512+i.2.1.val

theorem outputInjectiveCandidate76 (rows cols : Nat)  (fit : cols≤512) :
    Function.Injective (@outputAddressCandidate76 rows cols ) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressCandidate76 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWordsCandidate76 (rest : Algebra Word) (n0 : Nat) (rows cols : Nat) (s : State Word)
     (axes : AxesCandidate76 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤512)
    (left : MemoryAs s "candidate_vcat_6" 2048 (fun _=>bf plus16)) (right : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _=>bf plus16))
    (n0Fixed : n0=262144) (i : TileIndex [rows,cols]) (queryZero : i.1.val=0) :
    (workCandidate76 rest n0 rows cols s  axes).val.mem "candidate_vmm_3" (outputAddressCandidate76  i)=bf plus16 := by
  simp only [workCandidate76]
  erw [State.scatter_readback "candidate_vmm_3" (outputAddressCandidate76 ) _ _ i (outputInjectiveCandidate76 rows cols  colsFit)]
  try dsimp only
  simp only [n0Fixed]
  have a (l : Fin 2048) :
      (s.mem "candidate_vcat_6" ((i.1.val*2048+l.val)/262144%2*262144+(i.1.val*2048+l.val)/2048%128*2048+((i.1.val*2048+l.val)/262144%2*262144+(i.1.val*2048+l.val)/2048%128*2048+l.val%2048)/256%8*256+((i.1.val*2048+l.val)/262144%2*262144+(i.1.val*2048+l.val)/2048%128*2048+l.val%2048)%256)).read .bf16=store16 (plus16) := by
    have lFit := l.isLt
    simp only [queryZero,Nat.zero_mul,Nat.zero_add]
    have offset : l.val/262144%2*262144+l.val/2048%128*2048+
        (l.val/262144%2*262144+l.val/2048%128*2048+l.val%2048)/256%8*256+
        (l.val/262144%2*262144+l.val/2048%128*2048+l.val%2048)%256=l.val := by omega
    rw [offset,left _ lFit,read_bf]
  have b (l : Fin 2048) :
      (s.mem "candidate_vto_copy_6" (i.2.1.val%512*2048+l.val%2048)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply zero_result (projectionRest rest)
  intro l
  dsimp only
  rw [a l,b l]
  exact zero_product

#axiomsClean outputWordsCandidate76
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
