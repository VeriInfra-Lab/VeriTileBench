import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Algebra
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.MatrixWord

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity dotWords16 ordered_dot_bf16)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph (best)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
attribute [local irreducible] List.finRange TileShape.allIndices

/-- The value copied by a BF16 load followed by a BF16 store. Its source
state is the actual matrix result; this only describes its observation. -/
def bf16Cell (s : State Word) (r : RegionName) (i : Nat) : Cell Word :=
  Cell.mk .bf16 ((s.mem r i).read .bf16)

def BF16Corresponds (s t : State Word) (lhs rhs : RegionName) (width : Nat) : Prop :=
  ∀ i, i<width → bf16Cell s lhs i=t.mem rhs i

theorem rowSum {p q k : Nat} (rest : Algebra Word) (xs : Values Word .real [p,k])
    (ys : Values Word .real [q,k]) (i : Fin p) (j : Fin q)
    (same : ∀ l : Fin k, xs (i,l,PUnit.unit)=ys (j,l,PUnit.unit)) :
    (model rest).reduceSum (some .fp32) 1 Bool.false xs (i,PUnit.unit) =
    (model rest).reduceSum (some .fp32) 1 Bool.false ys (j,PUnit.unit) := by
  change store32 ((List.finRange k).foldl (fun a l=>FP.add .ieeeValue a (xs (i,l,PUnit.unit)).f32) zero32) =
    store32 ((List.finRange k).foldl (fun a l=>FP.add .ieeeValue a (ys (j,l,PUnit.unit)).f32) zero32)
  simp only [same]

theorem rowMax {p q k : Nat} (rest : Algebra Word) (xs : Values Word .real [p,k])
    (ys : Values Word .real [q,k]) (i : Fin p) (j : Fin q)
    (same : ∀ l : Fin k, xs (i,l,PUnit.unit)=ys (j,l,PUnit.unit)) :
    (model rest).reduceMax (some .fp32) 1 Bool.false xs (i,PUnit.unit) =
    (model rest).reduceMax (some .fp32) 1 Bool.false ys (j,PUnit.unit) := by
  change store32 ((List.finRange k).foldl
    (fun a l=>FP.MaximumExact.maximumValue a (xs (i,l,PUnit.unit)).f32) negativeInfinity) =
    store32 ((List.finRange k).foldl
    (fun a l=>FP.MaximumExact.maximumValue a (ys (j,l,PUnit.unit)).f32) negativeInfinity)
  simp only [same]

theorem rowArgmax {k : Nat} (positive : 0<k) (xs ys : Fin k → FP.Value .fp32)
    (same : ∀ l, xs l = ys l) : best positive xs = best positive ys := by
  rw [funext same]

theorem ordered_row_dot {p q k n : Nat} (rest : Algebra Word)
    (lhs : Values Word .bf16 [p,k]) (rhs : Values Word .bf16 [q,k])
    (u v : Values Word .bf16 [k,n]) (i : Fin p) (j : Fin q) (col : Fin n)
    (asame : ∀ l : Fin k, lhs (i,l,PUnit.unit)=rhs (j,l,PUnit.unit))
    (bsame : ∀ l : Fin k, u (l,col,PUnit.unit)=v (l,col,PUnit.unit)) :
    (model rest).cast none .fp32 .bf16
      (values (scalar (FA4MLA.arithmetic (elementary rest))) .bf16 .bf16 [] lhs u (i,col,PUnit.unit)) =
    (model rest).cast none .fp32 .bf16
      (values (scalar (FA4MLA.arithmetic (elementary rest))) .bf16 .bf16 [] rhs v (j,col,PUnit.unit)) := by
  simp only [ordered_dot_bf16,dotWords16,asame,bsame]

theorem flatten_relation {n width shift cstep : Nat} (positive : 0 < cstep)
    (s t : State Word) (lhs rhs : RegionName)
    (rows : ∀ i : Fin width, ∀ j : Fin cstep,
      s.mem lhs ((shift+i.val)*cstep+j.val) = t.mem rhs (i.val*cstep+j.val))
    (enough : n ≤ width*cstep) : Corresponds s t lhs rhs (shift*cstep) n := by
  intro i inside
  have inBlock := Nat.div_lt_iff_lt_mul positive |>.mpr (inside.trans_le enough)
  have inRow := Nat.mod_lt i positive
  have divMod := Nat.div_add_mod i cstep
  have addr : (i/cstep)*cstep+i%cstep=i := by rwa [Nat.mul_comm]
  have matched := rows ⟨i/cstep,inBlock⟩ ⟨i%cstep,inRow⟩
  simpa only [Fin.val_mk,Nat.add_mul,Nat.add_assoc,addr] using matched

#axiomsClean rowSum
#axiomsClean rowMax
#axiomsClean rowArgmax
#axiomsClean ordered_row_dot
#axiomsClean flatten_relation
end
end VeriTile.Triton.FP.ChunkedLM.DX
