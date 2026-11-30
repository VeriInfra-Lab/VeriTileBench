import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate76OutputWords

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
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
    (left : MemoryAs s "candidate_vcat_6" 2048 (fun _=>bf plus16)) (right : MemoryAs s "candidate_vto_copy_6" 1048576 (fun a=>bf plus16))
    (readLeft : 524288≤b "candidate_vcat_6") (readRight : 1048576≤b "candidate_vto_copy_6") (write : 131072≤b "candidate_vmm_3") (n0Fixed : n0=262144) :
    ∃ t, Trace (projectionModel rest) b (widthCandidate76 n0 256 512).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_3" 0=bf plus16 := by
  let a := prepareCandidate76 rest n0 256 512 s
  let valid := preparedCandidate76 rest n0 256 512 s
  let t := workCandidate76 rest n0 256 512 a.val valid
  have firstRun : Trace (projectionModel rest) b (startCandidate76 n0 256 512) s a.val :=
    ⟨a.property,safePrepareCandidate76 rest n0 256 512 s b⟩
  have ran : Trace (projectionModel rest) b (bodyCandidate76 n0 256 512) a.val t.val :=
    ⟨t.property,safeWorkCandidate76 rest n0 256 512 a.val valid b (by decide) (by decide) readLeft readRight write n0Fixed⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate76; rfl
  have same : ∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 262144≤off → a.val.mem r off=s.mem r off :=
    fun r off _=>congrFun (congrFun mem r) off
  have l := memory_preserve same (by decide : ("candidate_vcat_6" : RegionName) ≠ "candidate_vmm_3") left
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
    (left : MemoryAs s "candidate_vcat_6" 2048 (fun _=>bf plus16)) (right : MemoryAs s "candidate_vto_copy_6" 1048576 (fun a=>bf plus16))
    (readLeft : 524288≤b "candidate_vcat_6") (readRight : 1048576≤b "candidate_vto_copy_6") (write : 131072≤b "candidate_vmm_3") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 421).take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_3" 0=bf plus16 := by
  rw [←widthCandidate76_exact]
  exact runOutputCandidate76At rest b 262144 s left right readLeft readRight write rfl

#axiomsClean runOutputCandidate76
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
