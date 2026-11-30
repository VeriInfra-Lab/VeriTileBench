import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputProjectionCode
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.HeadOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OutputProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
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
    (left : HeadOutput.FirstRows s) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun _=>bf plus16))
    (n0Fixed : n0=131072) (i : TileIndex [rows,cols]) (queryZero : i.1.val=0) :
    (workCandidate76 rest n0 rows cols s  axes).val.mem "candidate_vmm_7" (outputAddressCandidate76  i)=bf plus16 := by
  simp only [workCandidate76]
  erw [State.scatter_readback "candidate_vmm_7" (outputAddressCandidate76 ) _ _ i (outputInjectiveCandidate76 rows cols  colsFit)]
  try dsimp only
  simp only [n0Fixed]
  have a (l : Fin 1024) :
      (let x := i.1.val * 1024 + l.val
       (s.mem "candidate_vbmm_3" ((x/131072%2*131072+x/1024%128*1024+l.val%1024)/128%8*32768+
         x/131072%2*16384+x/1024%128*128+(x/131072%2*131072+x/1024%128*1024+l.val%1024)%128)).read .bf16) =
        store16 plus16 := by
    let x := i.1.val * 1024 + l.val
    change (s.mem "candidate_vbmm_3" ((x/131072%2*131072+x/1024%128*1024+l.val%1024)/128%8*32768+
      x/131072%2*16384+x/1024%128*128+(x/131072%2*131072+x/1024%128*1024+l.val%1024)%128)).read .bf16 = _
    have h := l.isLt
    have same : (x/131072%2*131072+x/1024%128*1024+l.val%1024)/128%8*32768+
        x/131072%2*16384+x/1024%128*128+(x/131072%2*131072+x/1024%128*1024+l.val%1024)%128 =
        l.val/128%8*32768+l.val%128 := by dsimp only [x]; rw [queryZero]; omega
    rw [same,left ⟨l.val/128%8,by omega⟩ ⟨l.val%128,by omega⟩,read_bf]
  have b (l : Fin 1024) :
      (s.mem "candidate_vto_copy_6" (i.2.1.val%512*1024+l.val%1024)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply zero_result rest
  intro l
  dsimp only
  rw [a l,b l]
  exact zero_product

#axiomsClean outputWordsCandidate76
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OutputProjection
