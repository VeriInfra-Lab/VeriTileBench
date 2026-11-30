import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftValueSortPair
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftIndexSortPair
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightValueSortPair
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightIndexSortPair
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RouterScratch
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected backend canonicalNaN numberEq numberLt ranks_unchanged)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside Window)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000

def rankOriginalCode := original7.surfaceBody ++ original8.surfaceBody
def rankCandidateCode := candidate4.surfaceBody ++ candidate5.surfaceBody
def rankOriginalWrites : List Window := [("vsort_value",32768),("vsort_index",32768)]
def rankCandidateWrites : List Window := [("candidate_vsort_value",32768),("candidate_vsort_index",32768)]

structure Ranking (rest : Algebra Value32) (b : RegionName→Nat) (s t x y : State Value32) : Prop where
  originalTrace : Trace (selected rest) b rankOriginalCode s x
  candidateTrace : Trace (selected rest) b rankCandidateCode t y
  indices : Agree 32768 x y "vsort_index" "candidate_vsort_index"
  originalFrame : Frames rankOriginalWrites s x
  candidateFrame : Frames rankCandidateWrites t y

theorem select (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (leftData : 32768≤b "vwhere") (rightData : 32768≤b "candidate_vdiv")
    (leftVal : 32768≤b "vsort_value") (rightVal : 32768≤b "candidate_vsort_value")
    (leftInd : 32768≤b "vsort_index") (rightInd : 32768≤b "candidate_vsort_index")
    (law : ∀ j : Fin 32768, (s.mem "vwhere" j.val).read .real=canonicalNaN ((t.mem "candidate_vdiv" j.val).read .real)) :
    ∃ x y, Ranking rest b s t x y := by
  let data : Clean Value32 := fun j=>(t.mem "candidate_vdiv" j.val).read .real
  obtain ⟨sv,svTrace,svFrame,_⟩ := auxLeftValue_sorted (backend rest) numberEq numberLt auxLeftScratch b
    leftData leftVal s (canonicalNaN ∘ data) law
  obtain ⟨tv,tvTrace,tvFrame,_⟩ := auxRightValue_sorted (backend rest) numberEq numberLt auxRightScratch b
    rightData rightVal t data (fun _=>rfl)
  have leftAt (j : Fin 32768) : (sv.mem "vwhere" j.val).read .real=(canonicalNaN ∘ data) j := by
    rw [svFrame "vwhere" j.val (by simp [Outside,auxLeftScratch,plainScratch])]
    exact law j
  have rightAt (j : Fin 32768) : (tv.mem "candidate_vdiv" j.val).read .real=data j := by
    rw [tvFrame "candidate_vdiv" j.val (by simp [Outside,auxRightScratch,plainScratch])]
  obtain ⟨x,xi,xf,xw⟩ := auxLeftIndex_sorted (backend rest) numberEq numberLt auxLeftScratch b
    leftData leftInd sv (canonicalNaN ∘ data) leftAt
  obtain ⟨y,yi,yf,yw⟩ := auxRightIndex_sorted (backend rest) numberEq numberLt auxRightScratch b
    rightData rightInd tv data rightAt
  refine ⟨x,y,?_,?_,?_,svFrame.append xf,tvFrame.append yf⟩
  · rw [rankOriginalCode,←auxLeftSortedValue_exact,←auxLeftSortedIndex_exact]
    exact svTrace.concat xi
  · rw [rankCandidateCode,←auxRightSortedValue_exact,←auxRightSortedIndex_exact]
    exact tvTrace.concat yi
  · intro j
    change x.mem auxLeftScratch.sortedIndex j.val=y.mem auxRightScratch.sortedIndex j.val
    rw [xw j,yw j,ranks_unchanged data 128]

#axiomsClean select
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
