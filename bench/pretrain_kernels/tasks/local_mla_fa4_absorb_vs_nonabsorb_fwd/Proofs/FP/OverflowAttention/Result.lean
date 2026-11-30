import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate75
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate77
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MatrixCandidate76
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word) (complete : 1024≤rows)
    (input : FirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf nan16)) :
    MemoryAs (runCandidate75 rest rows s).val "candidate_vcat_4" 1024 (fun _=>bf nan16) := by
  intro i inside
  have j : i%128<128 := Nat.mod_lt _ (by decide)
  have g : i/128<8 := by omega
  have row : i/1024%256=0 := by omega
  have idx : (i/128%8*16384+i/1024%256*128+i%128)/16384%8=i/128 := by omega
  have localRow : i/1024%128=0 := by omega
  simp only [runCandidate75]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vcat_4" _ _ i (by omega)]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have accept : i/1024%256<128 := by omega
  rw [if_pos accept,idx,localRow,Nat.zero_mul,Nat.add_zero]
  have cell := input ⟨i/128,g⟩ ⟨i%128,j⟩
  change s.mem "candidate_vbmm_3" (i/128*16384+i%128)=bf nan16 at cell
  rw [cell,read_bf]
  rfl

#axiomsClean stageWordsCandidate75

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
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
    (left : MemoryAs s "candidate_vcat_4" 1024 (fun _=>bf nan16)) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun _=>bf plus16))
    (n0Fixed : n0=131072) (i : TileIndex [rows,cols]) (queryZero : i.1.val=0) :
    (workCandidate76 rest n0 rows cols s  axes).val.mem "candidate_vmm_3" (outputAddressCandidate76  i)=bf nan16 := by
  simp only [workCandidate76]
  erw [State.scatter_readback "candidate_vmm_3" (outputAddressCandidate76 ) _ _ i (outputInjectiveCandidate76 rows cols  colsFit)]
  try dsimp only
  simp only [n0Fixed]
  have a (l : Fin 1024) :
      (s.mem "candidate_vcat_4" ((i.1.val*1024+l.val)/131072%2*131072+(i.1.val*1024+l.val)/1024%128*1024+((i.1.val*1024+l.val)/131072%2*131072+(i.1.val*1024+l.val)/1024%128*1024+l.val%1024)/128%8*128+((i.1.val*1024+l.val)/131072%2*131072+(i.1.val*1024+l.val)/1024%128*1024+l.val%1024)%128)).read .bf16=store16 nan16 := by
    have lFit := l.isLt
    simp only [queryZero,Nat.zero_mul,Nat.zero_add]
    have offset : l.val/131072%2*131072+l.val/1024%128*1024+
        (l.val/131072%2*131072+l.val/1024%128*1024+l.val%1024)/128%8*128+
        (l.val/131072%2*131072+l.val/1024%128*1024+l.val%1024)%128=l.val := by omega
    rw [offset,left _ lFit,read_bf]
  have b (l : Fin 1024) :
      (s.mem "candidate_vto_copy_6" (i.2.1.val%512*1024+l.val%1024)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply nan_result rest
  · intro l
    simpa only using a l
  · intro l
    simpa only using b l

#axiomsClean outputWordsCandidate76
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem outputFrameCandidate76 {rows cols : Nat} (rest : Algebra Word) (n0 : Nat) (s : State Word)
    (axes : AxesCandidate76 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressCandidate76  i) :
    (workCandidate76 rest n0 rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workCandidate76]
  exact State.scatter_frame "candidate_vmm_3" (outputAddressCandidate76 ) _ _ r off
    (outside.imp_right fun h i _ => h i) _

attribute [local irreducible] prepareCandidate76 workCandidate76 in
theorem runOutputCandidate76At (rest : Algebra Word) (b : RegionName→Nat) (n0 : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vcat_4" 1024 (fun _=>bf nan16)) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun a=>bf plus16))
    (readLeft : 262144≤b "candidate_vcat_4") (readRight : 524288≤b "candidate_vto_copy_6") (write : 131072≤b "candidate_vmm_3") (n0Fixed : n0=131072) :
    ∃ t, Trace (model rest) b (widthCandidate76 n0 256 512).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_3" 0=bf nan16 := by
  let a := prepareCandidate76 rest n0 256 512 s
  let valid := preparedCandidate76 rest n0 256 512 s
  let t := workCandidate76 rest n0 256 512 a.val valid
  have firstRun : Trace (model rest) b (startCandidate76 n0 256 512) s a.val :=
    ⟨a.property,safePrepareCandidate76 rest n0 256 512 s b⟩
  have ran : Trace (model rest) b (bodyCandidate76 n0 256 512) a.val t.val :=
    ⟨t.property,safeWorkCandidate76 rest n0 256 512 a.val valid b (by decide) (by decide) readLeft readRight write n0Fixed⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate76; rfl
  have same : ∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 131072≤off → a.val.mem r off=s.mem r off :=
    fun r off _=>congrFun (congrFun mem r) off
  have l := memory_preserve same (by decide : ("candidate_vcat_4" : RegionName) ≠ "candidate_vmm_3") left
  have w := memory_preserve same (by decide : ("candidate_vto_copy_6" : RegionName) ≠ "candidate_vmm_3") right
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitCandidate76]
    exact firstRun.concat ran
  · intro r off outside
    have far : r≠"candidate_vmm_3" ∨ ∀ i : TileIndex [256,512], off≠outputAddressCandidate76 i := by
      refine outside.imp_right (fun h i => ?_)
      unfold outputAddressCandidate76
      have rFit := i.1.isLt
      have cFit := i.2.1.isLt
      omega
    exact (outputFrameCandidate76 rest n0 a.val valid r off far).trans (same r off outside)
  · let i : TileIndex [256,512] := (0,0,PUnit.unit)
    have value := outputWordsCandidate76 rest n0 256 512 a.val valid (by decide) (by decide) l w n0Fixed i rfl
    have atZero : outputAddressCandidate76 i=0 := by
      change (0 : Nat)*512+0=0
      rfl
    rw [atZero] at value
    exact value

theorem runOutputCandidate76 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "candidate_vcat_4" 1024 (fun _=>bf nan16)) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun a=>bf plus16))
    (readLeft : 262144≤b "candidate_vcat_4") (readRight : 524288≤b "candidate_vto_copy_6") (write : 131072≤b "candidate_vmm_3") :
    ∃ t, Trace (model rest) b candidate76.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_3" 0=bf nan16 := by
  rw [←widthCandidate76_exact]
  exact runOutputCandidate76At rest b 131072 s left right readLeft readRight write rfl

#axiomsClean runOutputCandidate76
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate77 (rest : Algebra Word) (rows : Nat) (s : State Word) (positive : 0<rows)
    (input : s.mem "candidate_vmm_3" 0=bf nan16) :
    (runCandidate77 rest rows s).val.mem "out" 0=bf nan16 := by
  simp only [runCandidate77]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "out" _ _ 0 positive]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change (Cell.mk .bf16 ((s.mem "candidate_vmm_3" 0).read .bf16))=_
  rw [input]
  rfl

#axiomsClean stageWordsCandidate77

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
