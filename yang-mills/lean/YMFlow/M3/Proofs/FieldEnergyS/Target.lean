module

public import YMFlow.Paper.Defs.AppBGraph

/-!
# l.fieldenergy, stage A3: sums over the target labels of a gauge condition

Under `GaugeTarget.IsRepOn` (`bℤ⁴`, the cell `{0,…,b-1}⁴`) every point carries at most `M` components of the target:
the translation by the coarse vector `-b⌊x/b⌋` maps those at `x` injectively to the finitely many components in the
cell. So a summable function of the points, read at the points of the components, is summable over the target labels,
with at most `M` times its sum.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {tg : GaugeTarget ℤ N T} {b : ℕ}

/-- The coarse vector `b⌊x/b⌋`. -/
def cbase (b : ℕ) (x : Pt ℤ) : Pt ℤ := fun i => (b : ℤ) * (x i / (b : ℤ))

theorem coarse_cbase (b : ℕ) (x : Pt ℤ) : InCoarseZ b (cbase b x) := fun _ => dvd_mul_right _ _

theorem coarse_neg {v : Pt ℤ} (hv : InCoarseZ b v) : InCoarseZ b (-v) := fun i => by
  simpa using (hv i).neg_right

theorem inCell_sub_cbase (hb : 0 < b) (x : Pt ℤ) : InCellB b (x - cbase b x) := fun i => by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have e : (x - cbase b x) i = x i % (b : ℤ) := by
    simp only [cbase, Pi.sub_apply]
    rw [Int.emod_def]
  rw [e]
  exact ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩

/-- **At most `M` components of the target at every point.** -/
theorem fiber_bound (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) :
    ∃ M : ℕ, ∀ x : Pt ℤ, {τ | tg.comp τ ∧ tg.site τ = x}.Finite ∧ {τ | tg.comp τ ∧ tg.site τ = x}.ncard ≤ M := by
  obtain ⟨-, -, -, h0, hadd, -, hsite, hcomp, hfin, -⟩ := htg
  refine ⟨Nat.card {τ : T // tg.comp τ ∧ InCellB b (tg.site τ)}, fun x => ?_⟩
  set v := cbase b x
  have hv : InCoarseZ b (-v) := coarse_neg (coarse_cbase b x)
  let f : {τ | tg.comp τ ∧ tg.site τ = x} → {τ : T // tg.comp τ ∧ InCellB b (tg.site τ)} := fun τ =>
    ⟨tg.shift (-v) τ.1, (hcomp _ hv _).2 τ.2.1, by
      rw [hsite _ hv, τ.2.2, ← sub_eq_add_neg]; exact inCell_sub_cbase hb x⟩
  have hf : Function.Injective f := by
    intro τ τ' h
    have h' : tg.shift (-v) τ.1 = tg.shift (-v) τ'.1 := congrArg Subtype.val h
    have hinv : ∀ σ, tg.shift v (tg.shift (-v) σ) = σ := fun σ => by
      rw [← hadd _ _ (coarse_cbase b x) hv, add_neg_cancel, h0]
    exact Subtype.ext (by rw [← hinv τ.1, h', hinv])
  haveI : Finite {τ : T // tg.comp τ ∧ InCellB b (tg.site τ)} := hfin
  haveI : Finite {τ | tg.comp τ ∧ tg.site τ = x} := Finite.of_injective f hf
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

open scoped Classical in
/-- **Sums over the target labels**: a summable nonnegative function of the points, read at the points of the
components, is summable over the target labels, with at most `M` times its sum. -/
theorem summable_target (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) :
    ∃ M : ℕ, ∀ (f : Pt ℤ → ℝ), Summable f → (∀ x, 0 ≤ f x) →
      Summable (fun τ : T => if tg.comp τ then f (tg.site τ) else 0) ∧
      ∑' τ : T, (if tg.comp τ then f (tg.site τ) else 0) ≤ M * ∑' x, f x := by
  classical
  obtain ⟨M, hM⟩ := fiber_bound hb htg
  refine ⟨M, fun f hf hf0 => ?_⟩
  have hg0 : ∀ τ, 0 ≤ if tg.comp τ then f (tg.site τ) else 0 := fun τ => by
    split_ifs
    · exact hf0 _
    · exact le_rfl
  have hpart : ∀ s : Finset T, ∑ τ ∈ s, (if tg.comp τ then f (tg.site τ) else 0) ≤ M * ∑' x, f x := by
    intro s
    rw [← Finset.sum_fiberwise_of_maps_to (g := tg.site) (t := s.image tg.site)
      (fun τ hτ => Finset.mem_image_of_mem _ hτ)]
    have hin : ∀ x ∈ s.image tg.site, ∑ τ ∈ s with tg.site τ = x, (if tg.comp τ then f (tg.site τ) else 0) ≤
        M * f x := by
      intro x _
      have e : ∑ τ ∈ s with tg.site τ = x, (if tg.comp τ then f (tg.site τ) else 0) =
          ∑ τ ∈ s with tg.site τ = x, (if tg.comp τ then f x else 0) :=
        Finset.sum_congr rfl fun τ hτ => by rw [(Finset.mem_filter.1 hτ).2]
      rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hf0 x)
      have hsub : ((({τ ∈ s | tg.site τ = x} : Finset T).filter fun τ => tg.comp τ : Finset T) : Set T) ⊆
          {τ | tg.comp τ ∧ tg.site τ = x} := fun τ hτ => by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hτ
        exact ⟨hτ.2, hτ.1.2⟩
      have h1 := Set.ncard_le_ncard hsub (hM x).1
      rw [Set.ncard_coe_finset] at h1
      exact_mod_cast h1.trans (hM x).2
    refine (Finset.sum_le_sum hin).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun x _ => hf0 x) (Nat.cast_nonneg _)
  have hs : Summable (fun τ : T => if tg.comp τ then f (tg.site τ) else 0) := summable_of_sum_le hg0 hpart
  exact ⟨hs, hs.tsum_le_of_sum_le hpart⟩

end YMFlow.M3.Proofs.FieldEnergyS
