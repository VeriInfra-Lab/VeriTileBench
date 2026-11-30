import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.MatrixSinkOriginal61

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

def outputAddressOriginal61 {rows cols : Nat}  (i : TileIndex [rows,cols]) : Nat :=
   i.1.val*512+i.2.1.val

theorem outputInjectiveOriginal61 (rows cols : Nat)  (fit : cols≤512) :
    Function.Injective (@outputAddressOriginal61 rows cols ) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressOriginal61 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWordsOriginal61 (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat) (s : State Word)
     (axes : AxesOriginal61 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤512)
    (left : MemoryAs s "vbmm_1" 524288 (fun _=>bf nan16)) (right : MemoryAs s "vto_copy_6" 1048576 (fun _=>bf plus16))
    (n0Fixed : n0=262144) (n1Fixed : n1=32768) (i : TileIndex [rows,cols])  :
    (workOriginal61 rest n0 n1 rows cols s  axes).val.mem "vmm_4" (outputAddressOriginal61  i)=bf nan16 := by
  simp only [workOriginal61]
  erw [State.scatter_readback "vmm_4" (outputAddressOriginal61 ) _ _ i (outputInjectiveOriginal61 rows cols  colsFit)]
  try dsimp only
  simp only [n0Fixed,n1Fixed]
  have a (l : Fin 2048) :
      (s.mem "vbmm_1" ((i.1.val*2048+l.val)/262144%2*262144+((i.1.val*2048+l.val)/262144%2*262144+(i.1.val*2048+l.val)/2048%128*2048+l.val%2048)/256%8*32768+(i.1.val*2048+l.val)/2048%128*256+((i.1.val*2048+l.val)/262144%2*262144+(i.1.val*2048+l.val)/2048%128*2048+l.val%2048)%256)).read .bf16=store16 (nan16) := by
    have lFit := l.isLt
    rw [left _ (by omega),read_bf]
  have b (l : Fin 2048) :
      (s.mem "vto_copy_6" (i.2.1.val%512*2048+l.val%2048)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply nan_result (projectionRest rest)
  · intro l
    simpa only using a l
  · intro l
    simpa only using b l

#axiomsClean outputWordsOriginal61
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
