module

public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Stiff.LocalMinimum.Remainder

/-!
# `GradRemainderLocal`, P2:L3115–3128

The jets of orders one to three of the incoming remainder are quartic in the displacements from
the spin at one of the differentiation sites. The configuration is folded about that spin: the
folded configuration is reached from the aligned one by a path with small weighted speed, along
which the flat jets are integrated, and it differs from the given one only at sites where the
chord is large, so that locality controls the difference.
-/

public section

open Set SigmaModel.Compact SigmaModel.CompactQuartic

namespace SigmaModel.GradRemainderLocal

noncomputable section

/-- Integration of the flat jets along the folding path about the spin at `o`. -/
private theorem folded_jets {n : ℕ} (hn : 3 ≤ n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : ℕ) [NeZero R] (τ B r : ℝ)
      (W : Config (Site R R) n → ℝ), 0 < B → 0 < r → IsRegularEnergy τ B r W →
      (∀ e : Sph n, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        iteratedFDeriv ℝ m (normalizedExtension W) (aligned e) = 0) →
      ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ o : Site R R,
      ∃ q' : Config (Site R R) n, q' ∈ chart τ ∧
        (∀ x, ‖(q x : Amb n) - q o‖ ≤ 1 / 2 → q x = q' x) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
          (∃ i, I i = o) → (∀ i, ‖v i‖ ≤ 1) →
          |jet W q' I v| ≤
            B * (D * ∑ x, Real.exp (-(r / 8) * siteDist o x) * ‖(q x : Amb n) - q o‖) ^ (4 - m) *
              Real.exp (-(r / 8) * diameter I) := by
  classical
  obtain ⟨D, hD, hfold⟩ := CompactFoldContract.proof n hn
  refine ⟨D, hD, ?_⟩
  intro R _ τ B r W hB hr hW hflat Q hQ o
  let P (s : ℝ) (x : Site R R) := compactFoldContract (Q o) (Q x) s
  let F := normalizedExtension W
  let M := ∑ x, Real.exp (-(r / 8) * siteDist o x) * ‖(Q x : Amb n) - Q o‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ U : Config (Site R R) n, U ∈ chart τ ∧ P s = fun x => (U x : Amb n) := by
    let U (x : Site R R) : Sph n :=
      ⟨P s x, mem_sphere_zero_iff_norm.mpr (((hfold (Q o) (Q x) (Q x)).1 s hs).1)⟩
    exact ⟨U, fun e => (((hfold (Q o) (Q e.1) (Q e.tip)).1 s hs).2.1).trans_lt (hQ e),
      rfl⟩
  have hdp (s : ℝ) :
      HasDerivAt P (fun x => deriv (compactFoldContract (Q o) (Q x)) s) s :=
    hasDerivAt_pi.mpr fun x => (fold_differentiable (Q o) (Q x) s).hasDerivAt
  have hf (m : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (m + 1 : ℕ) F (P s) := by
    obtain ⟨U, hU, he⟩ := hP s hs
    rw [he]
    exact (smooth_at_config hW.1 hU).of_le (by simp)
  have hz (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 3) : iteratedFDeriv ℝ m F (P 0) = 0 := by
    have he : P 0 = aligned (Q o) := funext fun x => (hfold (Q o) (Q x) (Q x)).2.1
    rw [he]
    exact hflat _ m hm hm'
  have hs (a : ℝ) (ha : r / 8 ≤ a) (s : ℝ) (hst : s ∈ Icc (0 : ℝ) 1) :
      ∑ x, Real.exp (-a * siteDist o x) * ‖deriv P s x‖ ≤ D * M := by
    rw [(hdp s).deriv, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hv := ((hfold (Q o) (Q x) (Q x)).1 s hst).2.2
    have he : Real.exp (-a * siteDist o x) ≤ Real.exp (-(r / 8) * siteDist o x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _))
    exact (mul_le_mul he hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h₄ (s : ℝ) (hst : s ∈ Icc (0 : ℝ) 1) (I : Fin 4 → Site R R)
      (u : Fin 4 → Amb n) (_ : ∃ j, I j = o) (hu : ∀ j, ‖u j‖ ≤ 1) :
      |iteratedFDeriv ℝ 4 F (P s) (fun j => Pi.single (I j) (u j))| ≤
        B * Real.exp (-r * diameter I) := by
    obtain ⟨U, hU, he⟩ := hP s hst
    rw [he]
    exact hW.2.2.1 U hU 4 (by decide) le_rfl I u hu
  have h₃ := ConditionalLocalMinimum.integrate_site_jet (m := 3) hr.le hB.le
    (mul_nonneg hD.le hM) (fun s _ => (hdp s).differentiableAt) (hf 3) (hz 3 (by decide) le_rfl)
    (hs (r / 2) (by linarith)) h₄
  have h₂ := ConditionalLocalMinimum.integrate_site_jet (m := 2)
    (show 0 ≤ r / 2 by positivity) (show 0 ≤ B * (D * M) by positivity) (mul_nonneg hD.le hM)
    (fun s _ => (hdp s).differentiableAt) (hf 2) (hz 2 (by decide) (by decide))
    (hs (r / 2 / 2) (by linarith)) h₃
  have h₁ := ConditionalLocalMinimum.integrate_site_jet (m := 1)
    (show 0 ≤ r / 2 / 2 by positivity) (show 0 ≤ B * (D * M) * (D * M) by positivity)
    (mul_nonneg hD.le hM) (fun s _ => (hdp s).differentiableAt) (hf 1) (hz 1 le_rfl (by decide))
    (hs (r / 2 / 2 / 2) (by linarith)) h₂
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨U, hU, he⟩ := hP 1 ht
  refine ⟨U, hU, fun x hx => ?_, fun m hm hm' I v ho hv => ?_⟩
  · apply Subtype.ext
    exact ((hfold (Q o) (Q x) (Q x)).2.2 (fold_agrees_of_chord hx)).symm.trans (congrFun he x)
  have hdec (a : ℝ) (ha : r / 8 ≤ a) :
      Real.exp (-a * diameter I) ≤ Real.exp (-(r / 8) * diameter I) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _))
  change |jet W U I v| ≤ B * (D * M) ^ (4 - m) * Real.exp (-(r / 8) * diameter I)
  unfold jet
  rw [← he]
  interval_cases m
  · refine (h₁ 1 ht I v ho hv).trans ?_
    exact mul_le_mul (le_of_eq (by ring)) (hdec (r / 2 / 2 / 2) (by linarith))
      (Real.exp_nonneg _) (by positivity)
  · refine (h₂ 1 ht I v ho hv).trans ?_
    exact mul_le_mul (le_of_eq (by ring)) (hdec (r / 2 / 2) (by linarith))
      (Real.exp_nonneg _) (by positivity)
  · refine (h₃ 1 ht I v ho hv).trans ?_
    exact mul_le_mul (le_of_eq (by ring)) (hdec (r / 2) (by linarith))
      (Real.exp_nonneg _) (by positivity)

/-- The locality factor at distance `l - 1` is paid by any lower bound of the weighted
displacement which comes from one large chord at distance `l`. -/
private theorem locality_absorb {B r M d : ℝ} {l k : ℕ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (hl : 1 ≤ l) (hk : k ≤ 3) (hM : (1 / 2 : ℝ) * Real.exp (-(r / 8) * l) ≤ M) :
    2 * B * Real.exp (-(r / 2) * ((l - 1 : ℕ) : ℝ)) * Real.exp (-(r / 2) * d) ≤
      16 * B * Real.exp (r / 2) * M ^ k * Real.exp (-(r / 8) * d) := by
  have hrl : 0 ≤ r * l := mul_nonneg hr (Nat.cast_nonneg _)
  have h₁ : (1 / 8 : ℝ) ≤ (1 / 2) ^ k := by
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
    exact le_trans (by norm_num) h
  have h₂ : Real.exp (-(r / 2) * l) ≤ Real.exp (-(r / 8) * l) ^ k := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_right hk' (show 0 ≤ r / 8 * l by positivity)
    nlinarith
  have h8 : Real.exp (-(r / 2) * l) ≤ 8 * M ^ k := by
    have h := (mul_le_mul h₁ h₂ (Real.exp_nonneg _) (by positivity)).trans_eq
      (mul_pow (1 / 2 : ℝ) (Real.exp (-(r / 8) * l)) k).symm
    have h' := h.trans (pow_le_pow_left₀ (by positivity) hM k)
    linarith
  have hshift : Real.exp (-(r / 2) * ((l - 1 : ℕ) : ℝ)) =
      Real.exp (r / 2) * Real.exp (-(r / 2) * l) := by
    rw [← Real.exp_add, Nat.cast_sub hl, Nat.cast_one]
    congr 1
    ring
  have hdec : Real.exp (-(r / 2) * d) ≤ Real.exp (-(r / 8) * d) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  rw [hshift]
  calc
    _ ≤ 2 * B * (Real.exp (r / 2) * (8 * M ^ k)) * Real.exp (-(r / 8) * d) := by
      gcongr
    _ = _ := by ring

/-- The change of a jet caused by folding: the changed sites have a large chord, so the distance
to the nearest of them is paid by the weighted displacement. -/
private theorem fold_error {R n : ℕ} [NeZero R] {τ B r : ℝ}
    {W : Config (Site R R) n → ℝ} (hW : IsRegularEnergy τ B r W) (hB : 0 < B) (hr : 0 < r)
    {q q' : Config (Site R R) n} (hq : q ∈ chart τ) (hq' : q' ∈ chart τ)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 3) (I : Fin m → Site R R) (v : Fin m → Amb n)
    (hv : ∀ j, ‖v j‖ ≤ 1) (i : Fin m)
    (hagree : ∀ x, ‖(q x : Amb n) - q (I i)‖ ≤ 1 / 2 → q x = q' x) :
    |jet W q I v - jet W q' I v| ≤ 16 * B * Real.exp (r / 2) *
      (∑ x, Real.exp (-(r / 8) * siteDist (I i) x) * ‖(q x : Amb n) - q (I i)‖) ^ (4 - m) *
        Real.exp (-(r / 8) * diameter I) := by
  classical
  let S := Finset.univ.filter fun x : Site R R => q x ≠ q' x
  by_cases hS : S.Nonempty
  swap
  · have he : q = q' := by
      funext x
      by_contra hx
      exact hS ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hsum : 0 ≤ ∑ x, Real.exp (-(r / 8) * siteDist (I i) x) * ‖(q x : Amb n) - q (I i)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    rw [← he, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB.le)
      (Real.exp_nonneg _)) (pow_nonneg hsum _)) (Real.exp_nonneg _)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S (siteDist (I i)) hS
  have hchanged : (1 / 2 : ℝ) < ‖(q x : Amb n) - q (I i)‖ := by
    by_contra! hh
    exact (Finset.mem_filter.mp hx).2 (hagree x hh)
  have hl : 1 ≤ siteDist (I i) x := by
    refine Nat.one_le_iff_ne_zero.mpr fun hh => ?_
    have hx' := (Bg.PathGeometry.dist_zero_iff (I i) x).mp hh
    rw [← hx', sub_self, norm_zero] at hchanged
    norm_num at hchanged
  have hball (y : Site R R) (hy : siteDist y (I i) ≤ siteDist (I i) x - 1) : q y = q' y := by
    by_contra hh
    rw [Bg.PathGeometry.dist_comm] at hy
    have h := hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    omega
  have hlocal := locality_with_diameter hW hB hr hq hq' hm hm' I v hv i
    (siteDist (I i) x - 1) hball
  have hlow : (1 / 2 : ℝ) * Real.exp (-(r / 8) * siteDist (I i) x) ≤
      ∑ y, Real.exp (-(r / 8) * siteDist (I i) y) * ‖(q y : Amb n) - q (I i)‖ := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun y => Real.exp (-(r / 8) * siteDist (I i) y) * ‖(q y : Amb n) - q (I i)‖)
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (Finset.mem_univ x))
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hchanged.le (Real.exp_nonneg _)
  exact hlocal.trans (locality_absorb hB.le hr.le (Nat.cast_nonneg _) hl (by omega) hlow)

end

end SigmaModel.GradRemainderLocal

namespace SigmaModel

open GradRemainderLocal in
/-- The incoming remainder on its chart is quartic in the local displacements.
P2:L3115–3128. -/
theorem GradRemainderLocal.proof : GradRemainderLocal.Stmt := by
  intro n hn r M M' hr hM
  obtain ⟨D, hD, hfold⟩ := folded_jets hn
  have hB : 0 < max M M' := lt_max_of_lt_left hM
  refine ⟨max M M' * (D + 1) ^ 3 + 16 * max M M' * Real.exp (r / 2), by positivity, ?_⟩
  intro R _ τ b p U K hτ hstep q hq m hm hm' I v hv i
  obtain ⟨hreg, hflat⟩ := ConditionalLocalMinimum.step_remainder_regular hτ hr hM hstep
  obtain ⟨q', hq', hagree, hjet⟩ :=
    hfold R τ (max M M') r (remainder K U) hB hr hreg hflat q hq (I i)
  have h₁ := hjet m hm hm' I v ⟨i, rfl⟩ hv
  have h₂ := fold_error hreg hB hr hq hq' hm hm' I v hv i hagree
  set S := ∑ x, Real.exp (-(r / 8) * siteDist (I i) x) * ‖(q x : Amb n) - q (I i)‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hpow : D ^ (4 - m) ≤ (D + 1) ^ 3 :=
    (pow_le_pow_left₀ hD.le (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h₁' : |Compact.jet (Compact.remainder K U) q' I v| ≤
      max M M' * (D + 1) ^ 3 * S ^ (4 - m) * Real.exp (-(r / 8) * Compact.diameter I) := by
    refine h₁.trans ?_
    rw [mul_pow, ← mul_assoc (max M M')]
    gcongr
  have htri := abs_sub_le (Compact.jet (Compact.remainder K U) q I v)
    (Compact.jet (Compact.remainder K U) q' I v) 0
  simp only [sub_zero] at htri
  exact htri.trans ((add_le_add h₂ h₁').trans_eq (by ring))

end SigmaModel
