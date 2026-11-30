import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalValueMatrix

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkValueOutput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionModel projectionRest)
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def outputAddressOriginal60 {rows cols : Nat} (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*16384+ i.1.val*128+i.2.1.val

theorem outputInjectiveOriginal60 (rows cols : Nat) (g : Nat) (fit : cols≤128) :
    Function.Injective (@outputAddressOriginal60 rows cols g) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressOriginal60 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWordsOriginal60 (rest : Algebra Word)  (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : AxesOriginal60 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : MemoryAs s "vto_copy_23" 264192 (fun _=>bf nan16)) (right : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
     (i : TileIndex [rows,cols])  :
    (workOriginal60 rest  rows cols s g axes).val.mem "vbmm_1" (outputAddressOriginal60 g i)=bf nan16 := by
  simp only [workOriginal60]
  erw [State.scatter_readback "vbmm_1" (outputAddressOriginal60 g) _ _ i (outputInjectiveOriginal60 rows cols g colsFit)]
  try dsimp only

  have a (l : Fin 128) :
      (s.mem "vto_copy_23" ((g%16*16384+i.1.val*128+l.val)/131072%2*132096+(g%16*16384+i.1.val*128+l.val)/16384%8*16512+(g%16*16384+i.1.val*128+l.val)/128%128*129+(g%16*16384+i.1.val*128+l.val)%128)).read .bf16=store16 (nan16) := by
    have lFit := l.isLt
    rw [left _ (by omega),read_bf]
  have b (l : Fin 128) :
      (s.mem "vmm_3" ((g%16*16384+l.val*128+i.2.1.val)/131072%2*262144+
        (g%16*16384+l.val*128+i.2.1.val)/128%128*2048+
        (g%16*16384+l.val*128+i.2.1.val)/16384%8*256+
        (g%16*16384+l.val*128+i.2.1.val)%128+128)).read .bf16=store16 plus16 := by
    let p := g%16*16384+l.val*128+i.2.1.val
    let address := p/131072%2*262144+p/128%128*2048+p/16384%8*256+p%128+128
    change (s.mem "vmm_3" address).read .bf16 = _
    have range : address < 524288 := by dsimp only [address]; omega
    rw [right _ range, read_bf]
    have outside : address % 256 ≠ 0 := by dsimp only [address]; omega
    rw [decide_eq_false outside]
    rfl
  apply nan_result (projectionRest rest)
  · intro l
    simpa only using a l
  · intro l
    simpa only using b l

#axiomsClean outputWordsOriginal60
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkValueOutput
