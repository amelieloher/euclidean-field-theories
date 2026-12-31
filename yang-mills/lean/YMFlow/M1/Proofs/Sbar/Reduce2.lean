module

public import YMFlow.M1.Proofs.Sbar.Reduce
public import YMFlow.M1.Proofs.Sbar.Fam
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Taylor.Taylor09

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem deriv_G_le (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 6)
    (es : Fin j → Link (Torus L)) (At : Fin i → (↥(Finset.univ : Finset (Link (Torus L))) → Lie N))
    (hAt1 : ∀ l e, ‖At l e‖ ≤ 1)
    (hAt0 : ∀ l (e : ↥(Finset.univ : Finset (Link (Torus L)))), (e : Link (Torus L)) ∉ Set.range es →
      At l e = 0)
    (U : Field (Torus L) (SU N)) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ (f : Link (Torus L)) (i' : ℕ), i' ≤ 6 →
      ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), supDeriv (d.E X) X i' ≤ ENNReal.ofReal B) :
    |derivX (Lib.OneStep.Gfun d) Finset.univ U i At| ≤ j * B := by
  classical
  set s : Finset ((Pt (Torus L) × PointSym) × Finset (Link (Torus L))) :=
    Finset.univ ×ˢ Lib.OneStep.Om L α with hs
  have hg : ∀ q ∈ s, ContDiffAt ℝ i
      (chart (fun V => d.E q.2 ((Lib.OneStep.Th L q.1).pull V)) Finset.univ U) 0 := by
    intro q _
    have hdep := d.E_dep q.2
    have := Lib.Resolvent.isCk_restrict (Finset.subset_univ _) (Lib.Taylor.dependsOn_pull' (Lib.OneStep.Th L q.1) hdep)
      (Lib.Taylor.isCk_pull' (Lib.OneStep.Th L q.1) hdep (d.E_smooth q.2))
    exact Lib.Taylor.contDiffAt_nat_of_isCk (k := 6) this U (by omega)
  have h1 := Lib.Taylor.derivX_avg_eq s (fun q V => d.E q.2 ((Lib.OneStep.Th L q.1).pull V)) (Lib.OneStep.fac L) Finset.univ U i hg
  have h2 : derivX (Lib.OneStep.Gfun d) Finset.univ U i At = Lib.OneStep.fac L * ∑ q ∈ s,
      derivX (fun V => d.E q.2 ((Lib.OneStep.Th L q.1).pull V)) Finset.univ U i At := by
    have : Lib.OneStep.Gfun d = fun V => Lib.OneStep.fac L * ∑ q ∈ s, d.E q.2 ((Lib.OneStep.Th L q.1).pull V) := rfl
    rw [this, h1]
    simp [smul_apply, sum_apply]
  have h3 : (‖derivX (Lib.OneStep.Gfun d) Finset.univ U i At‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (Lib.OneStep.fac L) *
      ∑ q ∈ s, (if (∃ e ∈ q.2, Lib.Taylor.lkS (Lib.OneStep.Th L q.1) e ∈ Set.range es) then supDeriv (d.E q.2) q.2 i else 0) := by
    rw [h2, nnnorm_mul]
    push_cast
    rw [Lib.OneStep.ofReal_fac_eq.symm]
    gcongr
    refine le_trans ?_ (Finset.sum_le_sum fun q hq => term_le d (Lib.OneStep.Th L q.1) q.2 i hi (by omega) es At
      hAt1 hAt0 U)
    exact_mod_cast nnnorm_sum_le _ _
  have h4 : ∑ q ∈ s, (if (∃ e ∈ q.2, Lib.Taylor.lkS (Lib.OneStep.Th L q.1) e ∈ Set.range es) then supDeriv (d.E q.2) q.2 i else 0) ≤
      (Fintype.card (Pt (Torus L) × PointSym) : ℝ≥0∞) * ((j : ℝ≥0∞) * ENNReal.ofReal B) := by
    rw [hs, Finset.sum_product]
    calc _ ≤ ∑ _g : Pt (Torus L) × PointSym, ((j : ℝ≥0∞) * ENNReal.ofReal B) :=
          Finset.sum_le_sum fun g _ => ?_
      _ = _ := by simp
    have hsurj := Finite.injective_iff_surjective.1 (Lib.Taylor.lkS_injective (Lib.OneStep.Th L g))
    have hfl : ∀ l : Fin j, ∃ f, Lib.Taylor.lkS (Lib.OneStep.Th L g) f = es l := fun l => hsurj (es l)
    choose fl hfl using hfl
    calc ∑ X ∈ Lib.OneStep.Om L α, (if (∃ e ∈ X, Lib.Taylor.lkS (Lib.OneStep.Th L g) e ∈ Set.range es) then supDeriv (d.E X) X i else 0)
        ≤ ∑ X ∈ Lib.OneStep.Om L α, ∑ l : Fin j, (if fl l ∈ X then supDeriv (d.E X) X i else 0) := by
          refine Finset.sum_le_sum fun X _ => ?_
          by_cases hc : ∃ e ∈ X, Lib.Taylor.lkS (Lib.OneStep.Th L g) e ∈ Set.range es
          · rw [if_pos hc]
            obtain ⟨e, he, l, hl⟩ := hc
            have hfe : fl l = e := Lib.Taylor.lkS_injective (Lib.OneStep.Th L g) ((hfl l).trans hl)
            have := Finset.single_le_sum (f := fun l : Fin j => if fl l ∈ X then supDeriv (d.E X) X i else 0)
              (fun _ _ => zero_le) (Finset.mem_univ l)
            refine le_trans ?_ this
            simp [hfe, he]
          · rw [if_neg hc]
            exact zero_le
      _ = ∑ l : Fin j, ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => fl l ∈ X), supDeriv (d.E X) X i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ _l : Fin j, ENNReal.ofReal B := Finset.sum_le_sum fun l _ => hB (fl l) i (by omega)
      _ = _ := by simp
  have h5 : (‖derivX (Lib.OneStep.Gfun d) Finset.univ U i At‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (j * B) := by
    refine h3.trans ((mul_le_mul_right h4 _).trans ?_)
    have hcard : (Fintype.card (Pt (Torus L) × PointSym) : ℝ) = (L : ℕ) ^ 4 * 384 := by
      rw [Fintype.card_prod, card_pointSym]
      simp [Pt, Torus, ZMod.card]
    have hfac : Lib.OneStep.fac L * ((Fintype.card (Pt (Torus L) × PointSym) : ℝ)) = 1 := by
      unfold Lib.OneStep.fac
      rw [hcard, card_pointSym]
      have : ((L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast L.ne_zero
      push_cast
      field_simp
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Lib.OneStep.fac_nonneg]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [← mul_assoc, hfac, one_mul]
  have h6 : ENNReal.ofReal |derivX (Lib.OneStep.Gfun d) Finset.univ U i At| ≤ ENNReal.ofReal (j * B) := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    exact h5
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6

end

end YMFlow.M1.Sbar
