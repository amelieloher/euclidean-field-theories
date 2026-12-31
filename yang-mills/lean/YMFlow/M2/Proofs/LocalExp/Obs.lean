module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Misc.Misc10

/-!
# p.local: the observable is bounded and integrable (Step 5, 12:367)

A smooth function `F` of the links of a finite set `X` is, on the torus of side `L`, the smooth function
`U ↦ F(periodic U)` (`torusObs`), continuous by the library (`continuous_of_isCk`), hence bounded on the
compact space of torus fields and integrable for every law. On a torus whose projection is injective on
`X` every field of `ℤ⁴` agrees on `X` with a periodic one, so `F` is bounded on all fields.
-/

public section

open MeasureTheory Filter

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ} {ε : ℝ}

/-- The chart of `torusObs L F` is the chart of `F` at the periodic field, composed with a continuous
linear map. -/
theorem isCk_torusObs (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (hdep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (L : ℕ+) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (torusObs L F) Finset.univ := by
  intro V
  let ℓ : (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) →L[ℝ] (X → Lie N) :=
    ContinuousLinearMap.pi fun e : X =>
      ContinuousLinearMap.proj (R := ℝ) ⟨projLink L e.1, Finset.mem_univ _⟩
  have h : chart (torusObs L F) Finset.univ V = chart F X (periodic L V) ∘ ℓ := by
    funext a
    simp only [chart, torusObs, Function.comp_apply]
    apply hdep
    intro e he
    have he' : e ∈ X := he
    simp [periodic, expMul, extendZero, he', ℓ]
  rw [h]
  have h0 : ℓ 0 = 0 := map_zero ℓ
  exact (by rw [h0]; exact hCk (periodic L V) : ContDiffAt ℝ _ (chart F X (periodic L V)) (ℓ 0)).comp 0
    ℓ.contDiff.contDiffAt

/-- `torusObs L F` is continuous. -/
theorem continuous_torusObs (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) (F : Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (hdep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (L : ℕ+) : Continuous (torusObs L F) :=
  YMFlow.Lib.Taylor.continuous_of_isCk hN hc (isCk_torusObs F X hdep hCk L)

/-- A torus on which the projection of links is injective on `X`. -/
theorem exists_side_injOn (X : Finset (Link ℤ)) : ∃ L : ℕ+, Set.InjOn (projLink L) (X : Set (Link ℤ)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ e ∈ X, ∀ α, |e.1 α| ≤ R := by
    refine ⟨∑ e ∈ X, ∑ α, (e.1 α).natAbs, fun e he α => ?_⟩
    have h1 : (e.1 α).natAbs ≤ ∑ α, (e.1 α).natAbs :=
      Finset.single_le_sum (f := fun α => (e.1 α).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
    have h2 : ∑ α, (e.1 α).natAbs ≤ ∑ e ∈ X, ∑ α, (e.1 α).natAbs :=
      Finset.single_le_sum (f := fun e : Link ℤ => ∑ α, (e.1 α).natAbs) (fun _ _ => Nat.zero_le _) he
    have : ((e.1 α).natAbs : ℤ) ≤ ((∑ e ∈ X, ∑ α, (e.1 α).natAbs : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
    rw [Int.abs_eq_natAbs]; exact this
  refine ⟨Nat.succPNat (2 * R), fun e he e' he' h => ?_⟩
  simp only [projLink, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext (funext fun α => ?_) h2
  have hα := congrFun h1 α
  simp only [proj] at hα
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hα
  obtain ⟨k, hk⟩ := hα
  have hc : (((Nat.succPNat (2 * R) : ℕ+) : ℕ) : ℤ) = 2 * R + 1 := by simp
  rw [hc] at hk
  have a1 := abs_le.1 (hR e he α)
  have a2 := abs_le.1 (hR e' he' α)
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : k ≤ -1 := by omega
      nlinarith
    · exact h
    · have : 1 ≤ k := by omega
      nlinarith
  rw [hk0, mul_zero] at hk
  linarith

/-- `F` is bounded on all fields of `ℤ⁴`. -/
theorem exists_bound (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) (F : Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (hdep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) : ∃ B : ℝ, ∀ U, |F U| ≤ B := by
  classical
  obtain ⟨L, hL⟩ := exists_side_injOn X
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusObs hN hc F X hdep hCk L).continuousOn
  refine ⟨B, fun U => ?_⟩
  let V : Field (Torus L) (SU N) := fun y =>
    if h : ∃ e ∈ X, projLink L e = y then U h.choose else 1
  have hV : F U = torusObs L F V := by
    apply hdep
    intro e he
    have hex : ∃ e' ∈ X, projLink L e' = projLink L e := ⟨e, he, rfl⟩
    simp only [periodic, V, dif_pos hex]
    have := hL hex.choose_spec.1 he hex.choose_spec.2
    rw [this]
  rw [hV]
  exact hB V (Set.mem_univ _)

/-- The law of `U_m` is a probability measure and `F` is integrable. -/
theorem prob_integrable (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) {K : Construction N ε} (F : Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (hdep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (Fl : Flow K) (m : ℕ) (hm : Fl.Def m) :
    IsProbabilityMeasure (Fl.law m hm) ∧ Integrable (torusObs (Fl.side m) F) (Fl.law m hm) := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  refine ⟨inferInstance, ?_⟩
  obtain ⟨B, hB⟩ := exists_bound hN hc F X hdep hCk
  have hcont := continuous_torusObs hN hc F X hdep hCk (Fl.side m)
  refine Integrable.of_bound hcont.aestronglyMeasurable B (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs]; exact hB _

end YMFlow.M2.Proofs.LocalExp
