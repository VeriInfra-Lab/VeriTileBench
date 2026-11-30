import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 11000000
attribute [local irreducible] List.finRange TileShape.allIndices

def headLane (query active : Bool) : FP.Value .bf16 :=
  if active then (if query then queryWord else keyWord) else plus16

def headLane32 (query active : Bool) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (headLane query active)

theorem projection_path (query active : Bool) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16) (headLane32 query active)=headLane32 query active ∧
    FP.add .ieeeValue zero32 (headLane32 query active)=headLane32 query active ∧
    FP.add .ieeeValue (headLane32 query active) zero32=headLane32 query active ∧
    FP.cast .bf16 .ieeeValue (headLane32 query active)=headLane query active := by
  cases query <;> cases active <;> decide +kernel

theorem one_mul_zero :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16) (FP.cast .fp32 .ieeeValue plus16)=zero32 := by
  decide +kernel

theorem head_projection_word {m k n : Nat} (rest : Algebra Word) (positive : 0<k)
    (lhs : Values Word .bf16 [m,k]) (rhs : Values Word .bf16 [k,n])
    (i : TileIndex [m,n]) (query active : Bool)
    (allPos : ∀ l : Fin k, lhs (i.1,l,PUnit.unit)=store16 one16)
    (atZero : rhs (⟨0,positive⟩,i.2.1,PUnit.unit)=store16 (headLane query active))
    (trailing : ∀ l : Fin k, l.val≠0 → rhs (l,i.2.1,PUnit.unit)=store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i)) = bf (headLane query active) := by
  have coefficients := projection_path query active
  have result : (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i)=store32 (headLane32 query active) := by
    apply sparse_dot_bf16 rest positive lhs rhs i (headLane32 query active) _ _
      coefficients.2.1 coefficients.2.2.1
    · rw [allPos,atZero]
      exact coefficients.1
    · intro l other
      rw [allPos,trailing l other]
      exact one_mul_zero
  rw [result]
  change bf (FP.cast .bf16 .ieeeValue (headLane32 query active))=_
  rw [coefficients.2.2.2]

theorem flattenWords {rows width : Nat} (output : RegionName) (s : State Word)
    (positive : 0<width) (f : Fin width → Cell Word)
    (words : ∀ i : TileIndex [rows,width], s.mem output (i.1.val*width+i.2.1.val)=f i.2.1) :
    MemoryAs s output (rows*width) (fun a =>
      f ⟨a%width, Nat.mod_lt _ positive⟩) := by
  intro a inside
  have row : a/width<rows := (Nat.div_lt_iff_lt_mul positive).2 (by simpa [Nat.mul_comm] using inside)
  have value := words (⟨a/width,row⟩,⟨a%width,Nat.mod_lt _ positive⟩,PUnit.unit)
  have offset : (a/width)*width+a%width=a := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div a width
  simpa only [offset] using value

#axiomsClean projection_path
#axiomsClean head_projection_word
#axiomsClean flattenWords
end
end VeriTile.Triton.FP.NonAbsorbWideScore
