module

public import YMFlow.M1.Proofs.Murp.Forms
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Torus.Torus01

/-!
# Statement 9.4 (c): the functions `F ∘ per_L` for `F ∈ 𝒜_c`

For `F` in the positive algebra and `h ≥ K + 3`, `F ∘ per_{2h}` is a bounded Borel gauge invariant
function of the links of `Λ_+ = {0 ≤ t < h}`.
-/

@[expose] public section

namespace YMFlow.M1.Murp

open YMFlow MeasureTheory Filter Topology

variable {N : ℕ}

/-- The function of the torus field `F ∘ per_L`. -/
def tilde (L : ℕ+) (F : Field ℤ (SU N) → ℝ) : Field (Torus L) (SU N) → ℝ :=
  fun U => F (periodic L U)

theorem val_lt_of_cast (L : ℕ+) (h : ℕ) (m : ℤ) (h0 : 0 ≤ m) (hm : m < h) (hh : h ≤ (L : ℕ)) :
    (((m : ℤ) : Torus L)).val < h := by
  have h1 := ZMod.val_intCast (n := (L : ℕ)) m
  have hL : (0 : ℤ) < (L : ℕ) := by exact_mod_cast L.pos
  have h2 : m % ((L : ℕ) : ℤ) = m := Int.emod_eq_of_lt h0 (by
    have : (h : ℤ) ≤ (L : ℕ) := by exact_mod_cast hh
    omega)
  rw [h2] at h1
  omega

theorem projLink_mem_plus (L : ℕ+) (h K : ℕ) (hLh : (L : ℕ) = 2 * h) (hKh : K + 3 ≤ h)
    (e : Link ℤ) (h0 : 0 ≤ e.1 3) (hK : e.1 3 ≤ K) : projLink L e ∈ LinkRP.PlusLinks L h := by
  have hh : h ≤ (L : ℕ) := by omega
  refine ⟨?_, ?_⟩
  · have := val_lt_of_cast L h (e.1 3) h0 (by omega) hh
    simpa [projLink, proj] using this
  · rw [Lib.Misc.projLink_tgt]
    have h3 : e.tgt 3 ≤ K + 1 := by
      by_cases hk : e.2 = 3 <;> simp [Link.tgt, unit, hk] <;> omega
    have h4 : 0 ≤ e.tgt 3 := by
      by_cases hk : e.2 = 3 <;> simp [Link.tgt, unit, hk] <;> omega
    exact val_lt_of_cast L h _ h4 (by omega) hh

/-- The data of a function of the positive algebra: a bound `K` of the time of its links. -/
theorem exists_bound {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    ∃ K : ℕ, ∃ Y : Finset (Link ℤ), DependsOn F ↑Y ∧ ∀ e ∈ Y, 0 ≤ e.1 3 ∧ e.1 3 ≤ K := by
  obtain ⟨_, _, Y, hY0, hY⟩ := hF
  refine ⟨Y.sup fun e => (e.1 3).toNat, Y, hY, fun e he => ⟨hY0 e he, ?_⟩⟩
  have := Finset.le_sup (f := fun e : Link ℤ => (e.1 3).toNat) he
  have h2 := hY0 e he
  omega

theorem tilde_measurable (L : ℕ+) {F : Field ℤ (SU N) → ℝ} (hF : Continuous F) :
    Measurable (tilde L F) :=
  hF.measurable.comp (measurable_periodic L)

theorem tilde_bounded (L : ℕ+) {F : Field ℤ (SU N) → ℝ} (hF : Continuous F) :
    ∃ C : ℝ, ∀ U, |tilde L F U| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun U => by simpa [tilde] using hC _ (Set.mem_univ _)⟩

theorem tilde_dependsOn (L : ℕ+) (h K : ℕ) (hLh : (L : ℕ) = 2 * h) (hKh : K + 3 ≤ h)
    {F : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (hY : DependsOn F ↑Y)
    (hYK : ∀ e ∈ Y, 0 ≤ e.1 3 ∧ e.1 3 ≤ K) :
    DependsOn (tilde L F) (LinkRP.PlusLinks L h) := by
  intro U U' hUU
  exact hY _ _ fun e he => hUU _ (projLink_mem_plus L h K hLh hKh e (hYK e he).1 (hYK e he).2)

theorem tilde_gaugeInv (L : ℕ+) {F : Field ℤ (SU N) → ℝ} (hF : GaugeInv F) :
    GaugeInv (tilde L F) := by
  intro g U
  simp only [tilde, Lib.Torus.periodic_gaugeAct]
  exact hF _ _

theorem plus_sub_half (L : ℕ+) (h : ℕ) (hLh : (L : ℕ) = 2 * h) :
    LinkRP.PlusLinks L h ⊆ linksWithin (InHalf L 3 0) := by
  intro e he
  have : (L : ℕ) / 2 = h := by omega
  refine ⟨?_, ?_⟩
  · have := he.1
    simp only [InHalf, Int.cast_zero, sub_zero]
    omega
  · have := he.2
    simp only [InHalf, Int.cast_zero, sub_zero]
    omega

end YMFlow.M1.Murp
