import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.OutputProjectionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.OutputProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem outputFrameCandidate76 {rows cols : Nat} (rest : Algebra Word) (n0 : Nat) (s : State Word)
    (axes : AxesCandidate76 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_7" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressCandidate76  i) :
    (workCandidate76 rest n0 rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workCandidate76]
  exact State.scatter_frame "candidate_vmm_7" (outputAddressCandidate76 ) _ _ r off
    (outside.imp_right fun h i _ => h i) _

attribute [local irreducible] prepareCandidate76 workCandidate76 in
theorem runOutputCandidate76At (rest : Algebra Word) (b : RegionName→Nat) (n0 : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_35" 1024 (fun _ => bf plus16)) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun a=>bf plus16))
    (readLeft : 262144≤b "candidate_vto_copy_35") (readRight : 524288≤b "candidate_vto_copy_6") (write : 131072≤b "candidate_vmm_7") (n0Fixed : n0=131072) :
    ∃ t, Trace (model rest) b (widthCandidate76 n0 256 512).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_7" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_7" 0=bf plus16 := by
  let a := prepareCandidate76 rest n0 256 512 s
  let valid := preparedCandidate76 rest n0 256 512 s
  let t := workCandidate76 rest n0 256 512 a.val valid
  have firstRun : Trace (model rest) b (startCandidate76 n0 256 512) s a.val :=
    ⟨a.property,safePrepareCandidate76 rest n0 256 512 s b⟩
  have ran : Trace (model rest) b (bodyCandidate76 n0 256 512) a.val t.val :=
    ⟨t.property,safeWorkCandidate76 rest n0 256 512 a.val valid b (by decide) (by decide) readLeft readRight write n0Fixed⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate76; rfl
  have same : ∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_7" ∨ 131072≤off → a.val.mem r off=s.mem r off :=
    fun r off _=>congrFun (congrFun mem r) off
  have l : MemoryAs a.val "candidate_vto_copy_35" 1024 (fun _ => bf plus16) :=
    memory_preserve same (by decide : ("candidate_vto_copy_35" : RegionName) ≠ "candidate_vmm_7") left
  have w := memory_preserve same (by decide : ("candidate_vto_copy_6" : RegionName) ≠ "candidate_vmm_7") right
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitCandidate76]
    exact firstRun.concat ran
  · intro r off outside
    have far : r≠"candidate_vmm_7" ∨ ∀ i : TileIndex [256,512], off≠outputAddressCandidate76 i := by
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
    (left : MemoryAs s "candidate_vto_copy_35" 1024 (fun _ => bf plus16)) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun a=>bf plus16))
    (readLeft : 262144≤b "candidate_vto_copy_35") (readRight : 524288≤b "candidate_vto_copy_6") (write : 131072≤b "candidate_vmm_7") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 529).take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_7" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_7" 0=bf plus16 := by
  rw [←widthCandidate76_exact]
  exact runOutputCandidate76At rest b 131072 s left right readLeft readRight write rfl

#axiomsClean runOutputCandidate76
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.OutputProjection
