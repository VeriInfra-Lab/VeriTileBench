import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateValueCut
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def fusedValueRanging (d : Scratch) : List ComputeStmt :=
  fusedValueRankStart d ++ [.forRangeDyn fusedValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (fusedValueRankLoop d)]

def fusedValueSelecting (d : Scratch) : List ComputeStmt :=
  fusedValueRanging d ++ (fusedValueCutStart d ++
    [.forRangeDyn fusedValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (fusedValueCutLoop d)])

theorem fusedValue_code (d : Scratch) : (fusedSortedValue d).surfaceBody=fusedValueSelecting d++fusedValueCutTail d := by
  rw [fusedValueRank_split,fusedValueCut_split]
  simp only [fusedValueSelecting,fusedValueRanging,List.append_assoc]

theorem fusedValue_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (fusedValueRanging d) s t ∧
      RankReady fusedValueRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := fusedValueRankSetup M d s
  have ready : RankReady fusedValueRanks d setup.val vals (computeRank eq lt vals 0) :=
    fusedValueRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady fusedValueRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (fusedValueRankLoop d) (z.setReg fusedValueRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (fusedValueRankLoop d) (z.setReg fusedValueRanks.other .nat [] (fun _=>cur)) ∧
        RankReady fusedValueRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := fusedValueRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,fusedValueRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact fusedValueRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d fusedValueRanks (fusedValueRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,fusedValueRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem fusedValue_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (fusedValueSelecting d) s t ∧
      CutReady fusedValueRanks fusedValueCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := fusedValue_ranks rest eq lt d s b bound vals read
  let setup := fusedValueCutSetup M d ranked vals ranks rankReady
  have ready : CutReady fusedValueRanks fusedValueCuts setup.val chosen (computeCut chosen 0) :=
    fusedValueCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady fusedValueRanks fusedValueCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (fusedValueCutLoop d) (z.setReg fusedValueCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (fusedValueCutLoop d) (z.setReg fusedValueCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady fusedValueRanks fusedValueCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := fusedValueCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,fusedValueCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact fusedValueCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b fusedValueRanks fusedValueCuts (fusedValueCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,fusedValueCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((fusedValueCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean fusedValue_code
#axiomsClean fusedValue_selects
end
end VeriTile.Triton.FP.RouterScratch
