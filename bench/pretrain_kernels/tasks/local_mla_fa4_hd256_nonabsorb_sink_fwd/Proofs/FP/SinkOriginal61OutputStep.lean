import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal61OutputWords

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

theorem outputFrameOriginal61 {rows cols : Nat} (rest : Algebra Word) (n0 n1 : Nat) (s : State Word)
    (axes : AxesOriginal61 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressOriginal61  i) :
    (workOriginal61 rest n0 n1 rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal61]
  exact State.scatter_frame "vmm_4" (outputAddressOriginal61 ) _ _ r off
    (outside.imp_right fun h i _ => h i) _

attribute [local irreducible] prepareOriginal61 workOriginal61 in
theorem runOutputOriginal61At (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : MemoryAs s "vbmm_1" 524288 (fun _=>bf nan16)) (right : MemoryAs s "vto_copy_6" 1048576 (fun a=>bf plus16))
    (readLeft : 524288≤b "vbmm_1") (readRight : 1048576≤b "vto_copy_6") (write : 131072≤b "vmm_4") (n0Fixed : n0=262144) (n1Fixed : n1=32768) :
    ∃ t, Trace (projectionModel rest) b (widthOriginal61 n0 n1 256 512).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm_4" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      t.mem "vmm_4" 0=bf nan16 := by
  let a := prepareOriginal61 rest n0 n1 256 512 s
  let valid := preparedOriginal61 rest n0 n1 256 512 s
  let t := workOriginal61 rest n0 n1 256 512 a.val valid
  have firstRun : Trace (projectionModel rest) b (startOriginal61 n0 n1 256 512) s a.val :=
    ⟨a.property,safePrepareOriginal61 rest n0 n1 256 512 s b⟩
  have ran : Trace (projectionModel rest) b (bodyOriginal61 n0 n1 256 512) a.val t.val :=
    ⟨t.property,safeWorkOriginal61 rest n0 n1 256 512 a.val valid b (by decide) (by decide) readLeft readRight write n0Fixed n1Fixed⟩
  have mem : a.val.mem=s.mem := by unfold a prepareOriginal61; rfl
  have same : ∀ (r : RegionName) (off : Nat), r≠"vmm_4" ∨ 262144≤off → a.val.mem r off=s.mem r off :=
    fun r off _=>congrFun (congrFun mem r) off
  have l := memory_preserve same (by decide : ("vbmm_1" : RegionName) ≠ "vmm_4") left
  have w := memory_preserve same (by decide : ("vto_copy_6" : RegionName) ≠ "vmm_4") right
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitOriginal61]
    exact firstRun.concat ran
  · intro r off outside
    have far : r≠"vmm_4" ∨ ∀ i : TileIndex [256,512], off≠outputAddressOriginal61 i := by
      refine outside.imp_right (fun h i => ?_)
      unfold outputAddressOriginal61
      have rFit := i.1.isLt
      have cFit := i.2.1.isLt
      omega
    exact (outputFrameOriginal61 rest n0 n1 a.val valid r off far).trans (same r off outside)
  · let i : TileIndex [256,512] := (0,0,PUnit.unit)
    have value := outputWordsOriginal61 rest n0 n1 256 512 a.val valid (by decide) (by decide) l w n0Fixed n1Fixed i
    have atZero : outputAddressOriginal61 i=0 := by
      change (0 : Nat)*512+0=0
      rfl
    rw [atZero] at value
    exact value

theorem runOutputOriginal61 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "vbmm_1" 524288 (fun _=>bf nan16)) (right : MemoryAs s "vto_copy_6" 1048576 (fun a=>bf plus16))
    (readLeft : 524288≤b "vbmm_1") (readRight : 1048576≤b "vto_copy_6") (write : 131072≤b "vmm_4") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 337).take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm_4" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      t.mem "vmm_4" 0=bf nan16 := by
  rw [←widthOriginal61_exact]
  exact runOutputOriginal61At rest b 262144 32768 s left right readLeft readRight write rfl rfl

#axiomsClean runOutputOriginal61
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
