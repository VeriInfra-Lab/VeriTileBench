import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal5
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal6
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected numberEq canonicalNaN)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

private theorem dense_address (j : Nat) (fit : j<32768) : j/128%256*128+j%128=j := by omega

private theorem flagged (rest : Algebra Value32) (n : Nat) (fit : n≤32768)
    (s : State Value32) (j : Fin n) :
    ((runOriginal5 rest n s).val.mem "visnan" j.val).read .bool =
      !numberEq ((s.mem "vdiv" j.val).read .real) ((s.mem "vdiv" j.val).read .real) := by
  simp only [runOriginal5]
  rw [PointwiseScratch.dense_at n "visnan" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    dense_address j.val (j.isLt.trans_le fit)]
  rfl

private theorem cleaned (rest : Algebra Value32) (n : Nat) (fit : n≤32768)
    (s : State Value32) (j : Fin n)
    (flag : (s.mem "visnan" j.val).read .bool =
      !numberEq ((s.mem "vdiv" j.val).read .real) ((s.mem "vdiv" j.val).read .real))
    (quiet : (s.mem "literal_nan" 0).read .real=FP.Value.qNaN .fp32) :
    ((runOriginal6 rest n s).val.mem "vwhere" j.val).read .real =
      canonicalNaN ((s.mem "vdiv" j.val).read .real) := by
  simp only [runOriginal6]
  rw [PointwiseScratch.dense_at n "vwhere" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    dense_address j.val (j.isLt.trans_le fit),flag,quiet]
  unfold canonicalNaN
  change (if (!numberEq ((s.mem "vdiv" j.val).read .real)
      ((s.mem "vdiv" j.val).read .real)) = Bool.true then FP.Value.qNaN .fp32
      else (s.mem "vdiv" j.val).read .real) = _
  split <;> rename_i h <;> simp_all

attribute [local irreducible] runOriginal5 runOriginal6 in
private theorem canonicalizeAt (rest : Algebra Value32) (n : Nat) (fit : n≤32768)
    (b : RegionName→Nat) (s : State Value32)
    (divBound : 32768≤b "vdiv") (flagBound : 32768≤b "visnan")
    (nanBound : 1≤b "literal_nan") (cleanBound : n≤b "vwhere")
    (quiet : (s.mem "literal_nan" 0).read .real=FP.Value.qNaN .fp32) :
    ∃ t, Trace (selected rest) b ((widthOriginal5 n).surfaceBody++(widthOriginal6 n).surfaceBody) s t ∧
      Frames [("visnan",n),("vwhere",n)] s t ∧
      (∀ j : Fin n, (t.mem "vwhere" j.val).read .real=canonicalNaN ((s.mem "vdiv" j.val).read .real)) := by
  let flags := runOriginal5 rest n s
  let output := runOriginal6 rest n flags.val
  have early : Trace (selected rest) b (widthOriginal5 n).surfaceBody s flags.val :=
    ⟨flags.property,safeOriginal5 rest n s b divBound fit (fit.trans flagBound)⟩
  have late : Trace (selected rest) b (widthOriginal6 n).surfaceBody flags.val output.val :=
    ⟨output.property,safeOriginal6 rest n flags.val b flagBound nanBound divBound fit cleanBound⟩
  have same j : flags.val.mem "vdiv" j=s.mem "vdiv" j :=
    frameOriginal5 rest n s _ _ (Or.inl (by decide))
  refine ⟨output.val,early.concat late,?_,?_⟩
  · intro r i exterior
    rw [frameOriginal6 rest n flags.val r i (exterior ("vwhere",n) (by simp)),
      frameOriginal5 rest n s r i (exterior ("visnan",n) (by simp))]
  · intro j
    have flag : (flags.val.mem "visnan" j.val).read .bool =
        !numberEq ((flags.val.mem "vdiv" j.val).read .real) ((flags.val.mem "vdiv" j.val).read .real) := by
      rw [same j.val]
      exact flagged rest n fit s j
    have stillQuiet : (flags.val.mem "literal_nan" 0).read .real=FP.Value.qNaN .fp32 := by
      rw [frameOriginal5 rest n s "literal_nan" 0 (Or.inl (by decide))]
      exact quiet
    change (((runOriginal6 rest n flags.val).val.mem "vwhere" j.val).read .real)=_
    rw [cleaned rest n fit flags.val j flag stillQuiet,same j.val]

theorem canonicalize (rest : Algebra Value32) (b : RegionName→Nat) (s : State Value32)
    (divBound : 32768≤b "vdiv") (flagBound : 32768≤b "visnan")
    (nanBound : 1≤b "literal_nan") (cleanBound : 32768≤b "vwhere")
    (quiet : (s.mem "literal_nan" 0).read .real=FP.Value.qNaN .fp32) :
    ∃ t, Trace (selected rest) b (original5.surfaceBody++original6.surfaceBody) s t ∧
      Frames [("visnan",32768),("vwhere",32768)] s t ∧
      (∀ j : Fin 32768, (t.mem "vwhere" j.val).read .real=canonicalNaN ((s.mem "vdiv" j.val).read .real)) := by
  rw [←widthOriginal5_exact,←widthOriginal6_exact]
  exact canonicalizeAt rest 32768 (Nat.le_refl _) b s divBound flagBound nanBound cleanBound quiet

#axiomsClean canonicalize
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
