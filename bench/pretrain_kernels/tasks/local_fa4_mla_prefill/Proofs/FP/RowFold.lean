import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel

namespace VeriTile.Triton.FP.FA4MLA
open VeriTile Triton

/-- Once every step fixes a value, so does the fold. -/
theorem foldl_fixed {α β : Type} (f : β → α → β) (items : List α) (fixed : β)
    (preserves : ∀ x ∈ items, f fixed x = fixed) : items.foldl f fixed = fixed := by
  induction items with
  | nil => rfl
  | cons a tail ih =>
    rw [List.foldl_cons, preserves a (by simp)]
    exact ih (fun x hx => preserves x (List.mem_cons_of_mem _ hx))

/-- Find the distinguished reduction lane without evaluating the rest of the tile. -/
theorem foldl_trigger {α β : Type} [DecidableEq α] (f : β → α → β)
    (items : List α) (needle : α) (initial final : β) (before : β → Prop)
    (seed : before initial) (seen : needle ∈ items) (unique : items.Nodup)
    (pre : ∀ b, before b → ∀ x ∈ items, x ≠ needle → before (f b x))
    (switch : ∀ b, before b → f b needle = final)
    (post : ∀ x ∈ items, x ≠ needle → f final x = final) : items.foldl f initial = final := by
  induction items generalizing initial with
  | nil => simp at seen
  | cons a tail ih =>
    rw [List.foldl_cons]
    by_cases distinguished : a = needle
    · subst a
      rw [switch initial seed]
      apply foldl_fixed f tail final
      intro x hx
      exact post x (List.mem_cons_of_mem _ hx) (fun same => (List.nodup_cons.mp unique).1 (same ▸ hx))
    · have later : needle ∈ tail :=
        (List.mem_cons.mp seen).resolve_left (fun h => distinguished h.symm)
      exact ih (f initial a) (pre initial seed a (List.mem_cons_self) distinguished) later (List.nodup_cons.mp unique).2
        (fun b hb x hx h => pre b hb x (List.mem_cons_of_mem _ hx) h)
        (fun x hx different => post x (List.mem_cons_of_mem _ hx) different)

#axiomsClean foldl_fixed
#axiomsClean foldl_trigger
end VeriTile.Triton.FP.FA4MLA
