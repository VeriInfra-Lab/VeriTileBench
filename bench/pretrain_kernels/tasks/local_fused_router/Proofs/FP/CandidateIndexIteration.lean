import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateIndexCut
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def fusedIndexRanging (d : Scratch) : List ComputeStmt :=
  fusedIndexRankStart d ++ [.forRangeDyn fusedIndexRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (fusedIndexRankLoop d)]

def fusedIndexSelecting (d : Scratch) : List ComputeStmt :=
  fusedIndexRanging d ++ (fusedIndexCutStart d ++
    [.forRangeDyn fusedIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (fusedIndexCutLoop d)])

theorem fusedIndex_code (d : Scratch) : (fusedSortedIndex d).surfaceBody=fusedIndexSelecting d++fusedIndexCutTail d := by
  rw [fusedIndexRank_split,fusedIndexCut_split]
  simp only [fusedIndexSelecting,fusedIndexRanging,List.append_assoc]

theorem fusedIndex_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (fusedIndexRanging d) s t ∧
      RankReady fusedIndexRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := fusedIndexRankSetup M d s
  have ready : RankReady fusedIndexRanks d setup.val vals (computeRank eq lt vals 0) :=
    fusedIndexRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady fusedIndexRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (fusedIndexRankLoop d) (z.setReg fusedIndexRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (fusedIndexRankLoop d) (z.setReg fusedIndexRanks.other .nat [] (fun _=>cur)) ∧
        RankReady fusedIndexRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := fusedIndexRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,fusedIndexRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact fusedIndexRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d fusedIndexRanks (fusedIndexRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,fusedIndexRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem fusedIndex_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (fusedIndexSelecting d) s t ∧
      CutReady fusedIndexRanks fusedIndexCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := fusedIndex_ranks rest eq lt d s b bound vals read
  let setup := fusedIndexCutSetup M d ranked vals ranks rankReady
  have ready : CutReady fusedIndexRanks fusedIndexCuts setup.val chosen (computeCut chosen 0) :=
    fusedIndexCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady fusedIndexRanks fusedIndexCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (fusedIndexCutLoop d) (z.setReg fusedIndexCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (fusedIndexCutLoop d) (z.setReg fusedIndexCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady fusedIndexRanks fusedIndexCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := fusedIndexCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,fusedIndexCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact fusedIndexCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b fusedIndexRanks fusedIndexCuts (fusedIndexCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,fusedIndexCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((fusedIndexCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean fusedIndex_code
#axiomsClean fusedIndex_selects
end
end VeriTile.Triton.FP.RouterScratch
