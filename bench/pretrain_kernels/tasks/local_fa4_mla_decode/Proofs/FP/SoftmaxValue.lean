import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Rows

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceMax reduceSum reduceIndex)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (cast_same)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def softmaxValue (rest : Algebra Word) (source : Values Word .real [rows,256])
    (row : Fin rows) (selected : Word) : Word :=
  let p := some ComputeDType.fp32
  let M := model rest
  M.cast p .real .real (M.binary p .real .div
    (M.unary p .exp (M.binary p .real .sub selected (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
    (M.reduceSum p 1 Bool.false
      (M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
        (M.reduceMax p 1 Bool.true source)) (row,PUnit.unit)))

theorem softmaxValue_eval (rest : Algebra Word) {rows : Nat} (source : Values Word .real [rows,256])
    (row : Fin rows) (logits : Fin 256→FP.Value .fp32) (chosen : Fin 256)
    (reads : ∀ j : Fin 256, source (row,j,PUnit.unit)=store32 (logits j))
    (peak denominator : FP.Value .fp32)
    (maxima : (List.finRange 256).foldl (fun acc j=>maximum32 acc (logits j)) negativeInfinity=peak)
    (sum : (List.finRange 256).foldl (fun acc j=>FP.add .ieeeValue acc
      (unnormalized rest (some .fp32) (logits j) peak).f32) zero32=denominator) :
    softmaxValue rest source row (store32 (logits chosen)) =
      store32 (FP.div .ieeeValue (unnormalized rest (some .fp32) (logits chosen) peak).f32 denominator) := by
  let p := some ComputeDType.fp32
  let M := model rest
  have maximum_read :
      (List.finRange 256).foldl (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32)
        negativeInfinity=peak := by
    simpa only [reads,store32] using maxima
  have flat : M.reduceMax p 1 Bool.false source (row,PUnit.unit)=store32 peak := by
    change store32 ((List.finRange 256).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  have kept : M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)=store32 peak := by
    change store32 ((List.finRange 256).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  let weights : Values Word .real [rows,256] :=
    M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
      (M.reduceMax p 1 Bool.true source)
  have weight (j : Fin 256) : weights (row,j,PUnit.unit)=unnormalized rest p (logits j) peak := by
    change M.unary p .exp (M.binary p .real .sub (source (row,j,PUnit.unit))
      (M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)))=_
    rw [reads,kept]
    rfl
  have total : M.reduceSum p 1 Bool.false weights (row,PUnit.unit)=store32 denominator := by
    change store32 ((List.finRange 256).foldl
      (fun acc j=>FP.add .ieeeValue acc (weights (row,j,PUnit.unit)).f32) zero32)=_
    simp only [weight]
    exact congrArg store32 sum
  unfold softmaxValue
  change M.cast p .real .real
    (M.binary p .real .div (M.unary p .exp (M.binary p .real .sub
      (store32 (logits chosen)) (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
      (M.reduceSum p 1 Bool.false weights (row,PUnit.unit))) = _
  rw [flat,total]
  rfl

#axiomsClean softmaxValue_eval
end
end VeriTile.Triton.FP.FA4MLA.Decode
