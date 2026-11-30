import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (dotWords16 ordered_dot_bf16 zero_products)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

def matrixOffset (i : TileIndex [rows,cols]) : Nat := i.1.val*1024+i.2.1.val

theorem matrix_injective (fit : cols≤1024) :
    Function.Injective (matrixOffset : TileIndex [rows,cols]→Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [matrixOffset] at same
  rw [show ri=rj from Fin.ext (by omega),show ci=cj from Fin.ext (by omega)]

theorem matrixWord (rest : Algebra Word) (i : TileIndex [rows,cols]) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (FA4MLA.arithmetic (elementary rest))) .bf16 .bf16 []
        (fun _ : TileIndex [rows,64]=>store16 plus16)
        (fun _ : TileIndex [64,cols]=>store16 plus16) i)) = bf plus16 := by
  rw [ordered_dot_bf16]
  have zero : dotWords16 (fun _ : TileIndex [rows,64]=>store16 plus16)
      (fun _ : TileIndex [64,cols]=>store16 plus16) i = zero32 := by
    unfold dotWords16
    apply zero_products
    intro j
    exact (show FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue plus16)
      (FP.cast .fp32 .ieeeValue plus16)=zero32 by decide +kernel)
  rw [zero]
  change bf (FP.cast .bf16 .ieeeValue zero32)=_
  rw [entries.2.1]

theorem flatten {rows : Nat} (s : State Word) (r : RegionName) (value : Cell Word)
    (row : ∀ i : TileIndex [rows,1024], s.mem r (matrixOffset i)=value) :
    Filled s r (rows*1024) value := by
  intro i inside
  have fit : i/1024<rows := by omega
  have kept : i%1024<1024 := Nat.mod_lt _ (by decide)
  have read := row (⟨i/1024,fit⟩,⟨i%1024,kept⟩,PUnit.unit)
  have addr : i/1024*1024+i%1024=i := by omega
  simpa only [matrixOffset,Fin.val_mk,addr] using read

#axiomsClean matrix_injective
#axiomsClean matrixWord
#axiomsClean flatten
end
end VeriTile.Triton.FP.ChunkedLM
