import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal3
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate121

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem matrixWords3_121 (rest : Algebra Word) (rows localRows cols : Nat) (s t : State Word)
    (leftAxes : AxesOriginal3 rows cols s) (rightAxes : AxesCandidate121 localRows cols t)
    (lhs : Corresponds s t "input0" "input0" 0 (320*64))
    (rhs : Corresponds s t "vmul" "candidate_vmul" 0 (1024*64))
    (i : Fin rows) (j : Fin localRows) (c : Fin cols)
    (fit : cols≤1024) (legal : j.val<32) (row : i.val=288+j.val) :
    (workOriginal3 rest rows cols s leftAxes).val.mem "vmm" (i.val*1024+c.val) =
      (workCandidate121 rest localRows cols t rightAxes).val.mem "candidate_vmm_13" (j.val*1024+c.val) := by
  have injective {m : Nat} : Function.Injective
      (fun z : TileIndex [m,cols] => z.1.val*1024+z.2.1.val) := by
    rintro ⟨i₁,j₁,⟨⟩⟩ ⟨i₂,j₂,⟨⟩⟩ equal
    have e₁ := j₁.isLt
    have e₂ := j₂.isLt
    dsimp only at equal
    rw [show i₁=i₂ from Fin.ext (by omega),show j₁=j₂ from Fin.ext (by omega)]
  simp only [workOriginal3,workCandidate121]
  rw [State.scatter_readback (shape:=[rows,cols]) "vmm" (fun z=>z.1.val*1024+z.2.1.val)
        _ _ (i,c,PUnit.unit) injective,
      State.scatter_readback (shape:=[localRows,cols]) "candidate_vmm_13" (fun z=>z.1.val*1024+z.2.1.val)
        _ _ (j,c,PUnit.unit) injective]
  let oldL : Values Word .bf16 [rows,64] := fun a => (s.mem "input0" (↑a.1 % 320 * 64 + ↑a.2.1 % 64)).read .bf16
  let newL : Values Word .bf16 [localRows,64] := fun a => (t.mem "input0" ((((↑a.1 * 64 + ↑a.2.1 + 18432) / 64) % 320) * 64 + (↑a.1 * 64 + ↑a.2.1 + 18432) % 64)).read .bf16
  let oldW : Values Word .bf16 [64,cols] := fun a => (s.mem "vmul" (↑a.2.1 % 1024 * 64 + ↑a.1 % 64)).read .bf16
  let newW : Values Word .bf16 [64,cols] := fun a => (t.mem "candidate_vmul" (↑a.2.1 % 1024 * 64 + ↑a.1 % 64)).read .bf16
  change Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (values (scalar (FA4MLA.arithmetic (elementary rest))) .bf16 .bf16 [] oldL oldW (i,c,PUnit.unit))) =
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (values (scalar (FA4MLA.arithmetic (elementary rest))) .bf16 .bf16 [] newL newW (j,c,PUnit.unit)))
  apply congrArg (Cell.mk .bf16)
  apply ordered_row_dot rest oldL newL oldW newW i j c
  · intro k
    have xbound : i.val < 320 := by omega
    have ybound : j.val < 32 := by omega
    have kbound := k.isLt
    dsimp only [oldL,newL]
    rw [Nat.mod_eq_of_lt xbound, Nat.mod_eq_of_lt kbound]
    have address : j.val*64+k.val+18432 = (j.val+288)*64+k.val := by omega
    have normalized : (j.val*64+k.val+18432)/64 = i.val := by omega
    have carry : (j.val*64+k.val+18432)%64 = k.val := by omega

    rw [normalized, Nat.mod_eq_of_lt xbound, carry]
    simpa only [Nat.zero_add] using congrArg (fun c => c.read .bf16) (lhs (i.val*64+k.val) (by omega))
  · intro k
    have col := c.isLt
    have lane := k.isLt
    dsimp only [oldW,newW]
    have m1 := Nat.mod_lt c.val (show 0<1024 by decide)
    have m2 := Nat.mod_lt k.val (show 0<64 by decide)
    simpa only [Nat.zero_add] using congrArg (fun x => x.read .bf16)
      (rhs (c.val%1024*64+k.val%64) (by omega))

#axiomsClean matrixWords3_121
end
end VeriTile.Triton.FP.ChunkedLM.DX
