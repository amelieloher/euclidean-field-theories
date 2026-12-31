module

public import SigmaModel.Proofs.Count.RuleDisk.Budget
public import SigmaModel.Statements.Step.Assembly

/-! The regularity bounds along complex lines (L6976, L7034–L7037). -/

public section

open scoped ENNReal

namespace SigmaModel.CountRuleDiskAux

open CountRemainder

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- A finite smooth-list norm provides majorants with the same budget. -/
theorem smooth_majorants [Nonempty (Sph n)] {T : Periods G} {r M : ℕ}
    {u p B : ℝ} (hu : 0 < u) (hB : 0 ≤ B) (F : TermFamily ℂ n G)
    (h : smoothNorm T r M u p F ≤ ENNReal.ofReal B) :
    ∃ N : G → Finset G → Finset (EdgeOf G) → ℝ,
      (∀ o P E, T.JetLe r u o E (F o P E) (N o P E)) ∧
      ∀ o (S : Finset (Finset G × Finset (EdgeOf G))),
        ∑ k ∈ S, Real.exp (p * T.load M k.1) * N o k.1 k.2 ≤ B := by
  have hsum (o : G) :=
    weighted_subsum (fun k : Finset G × Finset (EdgeOf G) => Real.exp (p * T.load M k.1))
      (fun k => jet T r u o k.2 (F o k.1 k.2)) (fun _ => Real.exp_pos _) hB
      ((le_iSup _ o).trans h)
  exact ⟨fun o P E => (jet T r u o E (F o P E)).toReal,
    fun o P E => attained_jet hu o E _ ((hsum o).1 (P, E)), fun o S => (hsum o).2 S⟩

/-- A finite cover norm provides majorants when the empty-support entries vanish. -/
theorem cover_majorants {T : Periods G} {M : ℕ} {p B : ℝ} (hB : 0 ≤ B)
    (K : WeightFamily ℂ n G) (h0 : ∀ E q, K ∅ E q = 0)
    (h : coverNorm T M p K ≤ ENNReal.ofReal B) :
    ∃ N : Finset G → Finset (EdgeOf G) → ℝ, (∀ P E q, ‖K P E q‖ ≤ N P E) ∧
      ∀ x (S : Finset (Finset G × Finset (EdgeOf G))), (∀ k ∈ S, x ∈ k.1) →
        ∑ k ∈ S, Real.exp (p * T.load M k.1) * N k.1 k.2 ≤ B := by
  classical
  let b (P : Finset G) (E : Finset (EdgeOf G)) := ⨆ q, ‖K P E q‖ₑ
  have hsum (x : G) :=
    weighted_subsum (fun k : Finset G × Finset (EdgeOf G) => Real.exp (p * T.load M k.1))
      (fun k => if x ∈ k.1 then b k.1 k.2 else 0) (fun _ => Real.exp_pos _) hB
      (by simpa only [mul_ite, mul_zero] using (le_iSup
        (fun x => ∑' k : Finset G × Finset (EdgeOf G),
          if x ∈ k.1 then ENNReal.ofReal (Real.exp (p * T.load M k.1)) * b k.1 k.2
          else 0) x).trans h)
  have hfin (P : Finset G) (E : Finset (EdgeOf G)) : b P E < ∞ := by
    by_cases hp : P.Nonempty
    · obtain ⟨x, hx⟩ := hp
      simpa [hx] using (hsum x).1 (P, E)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
      simp [b, h0]
  refine ⟨fun P E => (b P E).toReal, fun P E q => ?_, fun x S hx => ?_⟩
  · have := ENNReal.toReal_mono (hfin P E).ne (le_iSup (fun q => ‖K P E q‖ₑ) q)
    simpa [b] using this
  · refine le_trans (le_of_eq ?_) ((hsum x).2 S)
    exact Finset.sum_congr rfl fun k hk => by simp [hx k hk]

private theorem line_identity (a d z : ℂ) (t : ℝ) :
    a + z * (d - a) = (1 - (t : ℂ)) * a + (t : ℂ) * d + (z - (t : ℂ)) * (d - a) := by
  ring

private theorem norm_coefficients {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖1 - (t : ℂ)‖ = 1 - t ∧ ‖(t : ℂ)‖ = t := by
  constructor
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]

/-- Lower the derivative order and the load exponent of a smooth family. -/
theorem smooth_regular_lower [Nonempty (Sph n)] {T : Periods G}
    {r r' M : ℕ} {u p p' B : ℝ} {F : TermFamily ℂ n G}
    (h : F.IsRegular T r M u p B) (hu : 0 < u) (hr : r' ≤ r) (hp : p' ≤ p) :
    F.IsRegular T r' M u p' B := by
  have h' := h.mono_exp hu hp
  refine ⟨h'.scale_pos, h'.supp, h'.isLocal, h'.invariant,
    fun o P E q hq m A => (h'.smooth o P E q hq m A).of_le (by exact_mod_cast hr), ?_⟩
  obtain ⟨N, hN, hb⟩ := h'.bound
  exact ⟨N, fun o P E => Tools.jetLe_mono_order (hN o P E) hr hu.le, hb⟩

/-- The affine line of two smooth regular lists, with a separate budget on their difference. -/
theorem term_line [Nonempty (Sph n)] {T : Periods G} {r M : ℕ} {u p B D : ℝ}
    {F H : TermFamily ℂ n G} (hF : F.IsRegular T r M u p B)
    (hH : H.IsRegular T r M u p B) (hu : 0 < u) (hD : 0 ≤ D)
    (hd : smoothNorm T r M u p (H - F) ≤ ENNReal.ofReal D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    (F + z • (H - F)).IsRegular T r M u p (B + ‖z - (t : ℂ)‖ * D) := by
  refine ⟨hF.scale_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro o P E hn
    by_cases hf : F o P E = 0
    · apply hH.supp o P E
      intro hh
      apply hn
      simp [hf, hh]
    · exact hF.supp o P E hf
  · intro o P E q q' he
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      hF.isLocal o P E he, hH.isLocal o P E he]
  · intro o P E g q
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hF.invariant, hH.invariant]
  · intro o P E q hq m A
    exact (hF.smooth o P E q hq m A).add
      (((hH.smooth o P E q hq m A).sub (hF.smooth o P E q hq m A)).const_smul z)
  · obtain ⟨N, hN, hb⟩ := hF.bound
    obtain ⟨N', hN', hb'⟩ := hH.bound
    obtain ⟨V, hV, hv⟩ := smooth_majorants hu hD (H - F) hd
    obtain ⟨hc, hc'⟩ := norm_coefficients ht
    let c := ‖z - (t : ℂ)‖
    refine ⟨fun o P E => (1 - t) * N o P E + t * N' o P E + c * V o P E, ?_, ?_⟩
    · intro o P E
      have h₁ := Tools.jetLe_const_mul (1 - (t : ℂ)) (hN o P E) (hF.smooth o P E)
      have h₂ := Tools.jetLe_const_mul (t : ℂ) (hN' o P E) (hH.smooth o P E)
      have h₃ := Tools.jetLe_const_mul (z - (t : ℂ)) (hV o P E)
        (fun q hq m A => (hH.smooth o P E q hq m A).sub (hF.smooth o P E q hq m A))
      have h₁s q hq m A := (hF.smooth o P E q hq m A).const_smul (1 - (t : ℂ))
      have h₂s q hq m A := (hH.smooth o P E q hq m A).const_smul (t : ℂ)
      have h₃s q hq m A := ((hH.smooth o P E q hq m A).sub
        (hF.smooth o P E q hq m A)).const_smul (z - (t : ℂ))
      have hh := Tools.jetLe_add (Tools.jetLe_add h₁ h₂ h₁s h₂s) h₃
        (fun q hq m A => (h₁s q hq m A).add (h₂s q hq m A)) h₃s
      rw [hc, hc'] at hh
      convert hh using 1
      funext q
      exact line_identity (F o P E q) (H o P E q) z t
    · intro o S
      simp only [mul_add, Finset.sum_add_distrib]
      have hsum (α : ℝ) (A : G → Finset G → Finset (EdgeOf G) → ℝ) :
          (∑ k ∈ S, Real.exp (p * T.load M k.1) * (α * A o k.1 k.2)) =
            α * ∑ k ∈ S, Real.exp (p * T.load M k.1) * A o k.1 k.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum, hsum, hsum]
      calc
        _ ≤ (1 - t) * B + t * B + c * D := add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (hb o S) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (hb' o S) ht.1))
          (mul_le_mul_of_nonneg_left (hv o S) (norm_nonneg _))
        _ = _ := by dsimp [c]; ring

/-- The corresponding affine line of signed cover lists. -/
theorem cover_line {T : Periods G} {M : ℕ} {u p B D : ℝ}
    {F H : WeightFamily ℂ n G} (hF : F.IsRegular T M u p B)
    (hH : H.IsRegular T M u p B) (hD : 0 ≤ D)
    (hd : coverNorm T M p (H - F) ≤ ENNReal.ofReal D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    (F + z • (H - F)).IsRegular T M u p (B + ‖z - (t : ℂ)‖ * D) := by
  refine ⟨hF.scale_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro P E
    exact (hF.measurable P E).add (((hH.measurable P E).sub
      (hF.measurable P E)).const_smul z)
  · intro P E q q' he
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hF.isLocal P E he, hH.isLocal P E he]
  · intro P E q hn
    by_cases hf : F P E q = 0
    · apply hH.active P E q
      intro hh
      apply hn
      simp [hf, hh]
    · exact hF.active P E q hf
  · intro P E g q
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hF.invariant, hH.invariant]
  · have hzero (K : WeightFamily ℂ n G) (hK : K.IsRegular T M u p B) (E) (q) :
        K ∅ E q = 0 := by
      by_contra hn
      have hh := hK.active ∅ E q hn
      obtain ⟨e, he⟩ := hh.1
      have := hh.2.1 (show e.1 ∈ T.sites E from by
        classical
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
      simp at this
    obtain ⟨N, hN, hb⟩ := hF.bound
    obtain ⟨N', hN', hb'⟩ := hH.bound
    obtain ⟨V, hV, hv⟩ := cover_majorants hD (H - F)
      (fun E q => by simp [hzero F hF E q, hzero H hH E q]) hd
    obtain ⟨hc, hc'⟩ := norm_coefficients ht
    let c := ‖z - (t : ℂ)‖
    refine ⟨fun P E => (1 - t) * N P E + t * N' P E + c * V P E, ?_, ?_⟩
    · intro P E q
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, line_identity
        (F P E q) (H P E q) z t]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_mul, norm_mul, hc, hc']
        exact add_le_add (mul_le_mul_of_nonneg_left (hN P E q) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (hN' P E q) ht.1)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hV P E q) (norm_nonneg _)
    · intro x S hx
      simp only [mul_add, Finset.sum_add_distrib]
      have hsum (α : ℝ) (A : Finset G → Finset (EdgeOf G) → ℝ) :
          (∑ k ∈ S, Real.exp (p * T.load M k.1) * (α * A k.1 k.2)) =
            α * ∑ k ∈ S, Real.exp (p * T.load M k.1) * A k.1 k.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum, hsum, hsum]
      calc
        _ ≤ (1 - t) * B + t * B + c * D := add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (hb x S hx) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (hb' x S hx) ht.1))
          (mul_le_mul_of_nonneg_left (hv x S hx) (norm_nonneg _))
        _ = _ := by dsimp [c]; ring

end SigmaModel.CountRuleDiskAux
