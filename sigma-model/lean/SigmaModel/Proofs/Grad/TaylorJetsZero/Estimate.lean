module

public import SigmaModel.Proofs.Grad.TaylorJetsZero.Energy
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Bounds
import SigmaModel.Proofs.Grad.TaylorJetsZero.Lattice
import SigmaModel.Proofs.Grad.TaylorJetsZero.Jet
import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# The estimate of the jet in one scale, for `GradTaylorJetsZero`

P2:L3110–3128.  The sums of the kernels against the block weights, the nonvanishing of the
block means, and the bound of the jet of the energy by the scale of the chords of the coarse
field seen from the block of the fine label.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.LiftFlatScore

variable {g : Grid} {d : ℕ}

/-- The block weights against an exponential kernel on the fine torus. -/
theorem weighted_mass (hg : g.Legal) {κ β Me : ℝ} (hκ : 0 ≤ κ) (n : ℕ)
    (hn : (n : ℝ) * κ ≤ β / 2) (x : g.X)
    (hMe : ∑ y, Real.exp (-(β/2) * siteDist x y) ≤ Me) :
    ∑ y, Real.exp (-β * siteDist x y) *
      Real.exp (κ * siteDist (g.index x) (g.index y)) ^ n ≤ Real.exp (2 * n * κ) * Me := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hMe (Real.exp_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h : (siteDist (g.index x) (g.index y) : ℝ) ≤ siteDist x y + 2 := by
    exact_mod_cast block_dist_le g hg x y
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg n) hκ)
  have h2 := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) (siteDist x y))
  nlinarith

/-- The row of the precision at `x` against the block weights. -/
theorem kernel_sum (D : ConditionalData g d) (hg : g.Legal) (hφ : IsBump D.φ)
    {γ B csp κ Me : ℝ} (hK : IsQuadratic γ B csp D.incoming.K) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (h181 : 181 * κ ≤ csp) (x : g.X) (hQ1 : ∑ y, g.Q D.φ (g.index x) y = 1)
    (hMe : ∑ y, Real.exp (-csp * siteDist x y) ≤ Me) :
    ∑ y, |g.A D.φ D.incoming.K x y| *
      Real.exp (κ * siteDist (g.index x) (g.index y)) ^ 181 ≤
        B * Real.exp (362 * κ) * Me + 1 := by
  have hQ0 : ∀ Y z, 0 ≤ g.Q D.φ Y z := CompactMinimumComparison.Q_nonneg hφ g
  have hQQ (y : g.X) : ((g.Q D.φ)ᵀ * g.Q D.φ) x y =
      g.Q D.φ (g.index x) x * g.Q D.φ (g.index x) y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (g.index x)]
    · rfl
    · intro Y _ hY
      rw [Matrix.transpose_apply,
        CompactMinimumComparison.Q_support g D.φ Y x (Ne.symm hY), zero_mul]
    · simp
  have hx1 : g.Q D.φ (g.index x) x ≤ 1 :=
    (Finset.single_le_sum (f := fun z => g.Q D.φ (g.index x) z) (fun z _ => hQ0 _ z)
      (Finset.mem_univ x)).trans_eq hQ1
  have hterm (y : g.X) : |g.A D.φ D.incoming.K x y| *
      Real.exp (κ * siteDist (g.index x) (g.index y)) ^ 181 ≤
      B * (Real.exp (-(2 * csp) * siteDist x y) *
        Real.exp (κ * siteDist (g.index x) (g.index y)) ^ 181) + g.Q D.φ (g.index x) y := by
    have hA : |g.A D.φ D.incoming.K x y| ≤ B * Real.exp (-(2 * csp) * siteDist x y) +
        g.Q D.φ (g.index x) x * g.Q D.φ (g.index x) y := by
      unfold Grid.A
      rw [Matrix.add_apply, hQQ]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have h := hK.2.2.2 x y
        rwa [show -2 * csp * (siteDist x y : ℝ) = -(2 * csp) * siteDist x y by ring] at h
      · rw [abs_of_nonneg (mul_nonneg (hQ0 _ _) (hQ0 _ _))]
    refine (mul_le_mul_of_nonneg_right hA (pow_nonneg (Real.exp_nonneg _) _)).trans ?_
    rw [add_mul, mul_assoc]
    refine add_le_add le_rfl ?_
    by_cases h : g.index y = g.index x
    · rw [h, (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero, mul_zero,
        Real.exp_zero, one_pow, mul_one]
      exact mul_le_of_le_one_left (hQ0 _ _) hx1
    · rw [CompactMinimumComparison.Q_support g D.φ _ y h, mul_zero, zero_mul]
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [Finset.sum_add_distrib, hQ1, ← Finset.mul_sum, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hB) le_rfl
  have h := weighted_mass (β := 2 * csp) hg hκ 181 (by push_cast; linarith) x (Me := Me)
    (by rwa [show -(2 * csp / 2) = -csp by ring])
  rwa [show 2 * ((181 : ℕ) : ℝ) * κ = 362 * κ by push_cast; ring] at h

variable {a B κ : ℝ}

/-- The block mean of the predicted spins is near the coarse spin of the block. -/
theorem bmean_ne (S : Setup d a B κ) {s cs : ℝ} (hs : 0 < s)
    (hpdir : ∀ y, Scaled s 1 (cs * S.om (S.g.index y) ^ 30)
      (fun t => pdir S.D y (S.path t) - hat ((S.path t).1 S.X)))
    (hQ0 : ∀ y, 0 ≤ S.g.Q S.D.φ S.X y) (hQ1 : ∑ y, S.g.Q S.D.φ S.X y = 1)
    (hQs : ∀ Y y, S.g.index y ≠ Y → S.g.Q S.D.φ Y y = 0) (hsm : cs * s ≤ 1/2) :
    bmean S.D S.V S.E S.X (basePoint S.V) ≠ 0 := by
  set e : Amb (d+1) := (S.V S.X : Amb (d+1)) with he
  have hv (y : S.g.X) (hy : S.g.index y = S.X) : ‖S.D.pred S.V y - e‖ ≤ 1/2 := by
    have h := (hpdir y).value hs
    rw [S.pdir_zero, S.hat_coarse_zero, hy, S.om_centre, one_pow, mul_one, pow_one] at h
    exact h.trans hsm
  have hb : bmean S.D S.V S.E S.X (basePoint S.V) - e =
      ∑ y, S.g.Q S.D.φ S.X y • (S.D.pred S.V y - e) := by
    unfold bmean
    simp only [spin_base S.D S.V S.E S.hE, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [hQ1, one_smul]
  have h : ‖bmean S.D S.V S.E S.X (basePoint S.V) - e‖ ≤ 1/2 := by
    rw [hb]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun y => S.g.Q S.D.φ S.X y * (1/2))
      fun y _ => ?_) (by rw [← Finset.sum_mul, hQ1, one_mul])
    rw [norm_smul, Real.norm_of_nonneg (hQ0 y)]
    by_cases hy : S.g.index y = S.X
    · exact mul_le_mul_of_nonneg_left (hv y hy) (hQ0 y)
    · rw [hQs _ _ hy, zero_mul, zero_mul]
  intro h0
  rw [h0, zero_sub, norm_neg, he, show ‖(S.V S.X : Amb (d+1))‖ = 1 by simp] at h
  norm_num at h

/-- The chords of the predicted spins seen from a site of the centre block. -/
theorem chord_sum (S : Setup d a B κ) (hg : S.g.Legal) (hκ : 0 ≤ κ) {s cs csp Me : ℝ}
    (hs : 0 < s) (hcs : 0 ≤ cs) (h30 : 30 * κ ≤ csp / 16) {x : S.g.X}
    (hx : S.g.index x = S.X)
    (hpdir : ∀ y, Scaled s 1 (cs * S.om (S.g.index y) ^ 30)
      (fun t => pdir S.D y (S.path t) - hat ((S.path t).1 S.X)))
    (hMe : ∑ y, Real.exp (-(csp/16) * siteDist x y) ≤ Me) :
    ∑ y, Real.exp (-(csp/8) * siteDist x y) * ‖S.D.pred S.V y - S.D.pred S.V x‖ ≤
      2 * cs * Real.exp (60 * κ) * Me * s := by
  set e : Amb (d+1) := (S.V S.X : Amb (d+1)) with he
  have hv (y : S.g.X) : ‖S.D.pred S.V y - e‖ ≤ cs * S.om (S.g.index y) ^ 30 * s := by
    have h := (hpdir y).value hs
    rwa [S.pdir_zero, S.hat_coarse_zero, pow_one] at h
  have hterm (y : S.g.X) : ‖S.D.pred S.V y - S.D.pred S.V x‖ ≤
      2 * cs * s * S.om (S.g.index y) ^ 30 := by
    have h1 := hv y
    have h2 := hv x
    rw [hx, S.om_centre, one_pow, mul_one] at h2
    have h3 : cs * s ≤ cs * S.om (S.g.index y) ^ 30 * s := by
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hcs ?_) hs.le
      exact one_le_pow₀ (S.one_le_om hκ _)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (S.D.pred S.V y) e (S.D.pred S.V x)
    rw [norm_sub_rev e] at h4
    linear_combination h4 + h1 + h2 + h3
  have hm := weighted_mass (β := csp/8) hg hκ 30 (by push_cast; linarith) x (Me := Me)
    (by rwa [show -(csp / 8 / 2) = -(csp/16) by ring])
  rw [show 2 * ((30 : ℕ) : ℝ) * κ = 60 * κ by push_cast; ring, hx] at hm
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hterm y)
    (Real.exp_nonneg _)).trans ?_
  have h2 : 0 ≤ 2 * cs * s := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm h2).trans_eq (by ring))
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun y _ => by unfold Setup.om; ring).le

/-- The block term of the centre block and the pairs through `x`. -/
theorem quart_scaled (S : Setup d a B κ) (hκ : 0 ≤ κ) {s co cp KA : ℝ} (hcp : 0 ≤ cp)
    {x : S.g.X} (hx : S.g.index x = S.X)
    (hsym : (S.g.A S.D.φ S.D.incoming.K)ᵀ = S.g.A S.D.φ S.D.incoming.K)
    (hobs : Scaled s 4 co (fun t => obs S.D S.V S.E S.X (S.path t)))
    (hpair : ∀ y y', Scaled s 4 (cp * S.om (S.g.index y) ^ 181 * S.om (S.g.index y') ^ 60)
      (fun t => pair S.D S.V S.E y y' (S.path t)))
    (hKA : ∑ y, |S.g.A S.D.φ S.D.incoming.K x y| * S.om (S.g.index y) ^ 181 ≤ KA) :
    Scaled s 4 (co + 2 * cp * KA) (fun t => obs S.D S.V S.E S.X (S.path t) +
      ∑ y, ∑ y', if y = x ∨ y' = x then
        S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) else 0) := by
  set A := S.g.A S.D.φ S.D.incoming.K with hA
  set F : S.g.X → S.g.X → ℝ := fun y y' =>
    |A y y'| * (cp * S.om (S.g.index y) ^ 181 * S.om (S.g.index y') ^ 60) with hF
  have hF0 (y y') : 0 ≤ F y y' :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hcp (pow_nonneg (S.om_pos _).le _))
      (pow_nonneg (S.om_pos _).le _))
  have hone (y y' : S.g.X) : Scaled s 4 (if y = x ∨ y' = x then F y y' else 0)
      (fun t => if y = x ∨ y' = x then A y y' * pair S.D S.V S.E y y' (S.path t) else 0) := by
    split
    · exact (hpair y y').const_smul (A y y')
    · have h := (hpair y y').const_smul 0
      simpa only [norm_zero, zero_mul, zero_smul] using h
  have hsum := Scaled.sum (s := s) (n := 4) Finset.univ (fun y _ =>
    Scaled.sum (s := s) (n := 4) Finset.univ fun y' _ => hone y y')
  refine (hobs.add hsum).mono (add_le_add le_rfl ?_)
  have hsplit (y y' : S.g.X) : (if y = x ∨ y' = x then F y y' else 0) ≤
      (if y = x then F y y' else 0) + (if y' = x then F y y' else 0) := by
    have := hF0 y y'
    by_cases h1 : y = x <;> by_cases h2 : y' = x <;> simp [h1, h2] at this ⊢
    exact this
  refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hsplit y y').trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun y y' => if y = x then F y y' else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hxx : S.om (S.g.index x) = 1 := by rw [hx, S.om_centre]
  have h1 : ∑ y', F x y' ≤ cp * KA := by
    refine le_trans (Finset.sum_le_sum
      (g := fun y' => cp * (|A x y'| * S.om (S.g.index y') ^ 181)) fun y' _ => ?_) ?_
    · have h : S.om (S.g.index y') ^ 60 ≤ S.om (S.g.index y') ^ 181 :=
        pow_le_pow_right₀ (S.one_le_om hκ _) (by norm_num)
      have := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg (A x y')) hcp)
      simp only [hF, hxx, one_pow, mul_one]
      linear_combination this
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hKA hcp
  have h2 : ∑ y, F y x ≤ cp * KA := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl
      (g := fun y => cp * (|A x y| * S.om (S.g.index y) ^ 181)) fun y _ => ?_)) ?_
    · have h : A y x = A x y := by
        rw [← Matrix.transpose_apply A x y, hsym]
      simp only [hF, hxx, one_pow, mul_one, h]
      ring
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hKA hcp
  linear_combination h1 + h2

/-- The jet of the energy in the scale `s` of the chords, up to the area of the site `x`. -/
theorem jet_bound (S : Setup d a B κ) (hg : S.g.Legal) (hκ : 0 ≤ κ)
    {x : S.g.X} {l₀ : Fin S.j} (hl : S.I l₀ = Sum.inl x) (hx : S.g.index x = S.X)
    {s cs csp Me2 Me3 Aq CR : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hcs : 0 ≤ cs)
    (h30 : 30 * κ ≤ csp / 16) (h151 : 151 * κ ≤ csp / 48)
    (hMe2 : ∑ y, Real.exp (-(csp/16) * siteDist x y) ≤ Me2)
    (hMe3 : ∑ y, Real.exp (-(csp/48) * siteDist x y) ≤ Me3)
    (hpdir : ∀ y, Scaled s 1 (cs * S.om (S.g.index y) ^ 30)
      (fun t => pdir S.D y (S.path t) - hat ((S.path t).1 S.X)))
    (hspin : ∀ y, JetAt 3 (fun t => spin S.D S.V S.E y (S.path t)) 0
      (cs * S.om (S.g.index y) ^ 151))
    (hquart : Scaled s 4 Aq (fun t => obs S.D S.V S.E S.X (S.path t) +
      ∑ y, ∑ y', if y = x ∨ y' = x then
        S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) else 0))
    (harea : ContDiffAt ℝ 3 (fun t => area x (S.path t)) 0)
    (hQs : ∀ Y y, S.g.index y ≠ Y → S.g.Q S.D.φ Y y = 0)
    (hsm : ContDiffAt ℝ 3 (energy S.D S.V S.E) (basePoint S.V))
    (hsplit : ∀ᶠ r in 𝓝 (basePoint (d := d) S.V), energy S.D S.V S.E r =
      normalizedExtension (remainder S.D.incoming.K S.D.incoming.U)
          (fun y => spin S.D S.V S.E y r) +
        ∑ Y, obs S.D S.V S.E Y r +
        ∑ y, ∑ y', S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' r +
        coarsePart S.D r + (∑ y, area y r) / (2 * S.D.b))
    (hF : ContDiffAt ℝ 3 (normalizedExtension (remainder S.D.incoming.K S.D.incoming.U))
      (fun y => S.D.pred S.V y))
    (hR : ∀ (Q : (Fin S.j → ℝ) → S.g.X → Amb (d+1)),
      (∀ y, Q 0 y = S.D.pred S.V y) →
      ContDiffAt ℝ 3 (normalizedExtension (remainder S.D.incoming.K S.D.incoming.U)) (Q 0) →
      ContDiffAt ℝ 3 Q 0 →
      (∀ y, y ≠ x → ∀ᶠ t in 𝓝 0, Q t y = Q (Function.update t l₀ 0) y) →
      ∀ (A : S.g.X → ℝ),
      (∀ y k, 1 ≤ k → k ≤ S.j → ‖iteratedFDeriv ℝ k (fun t => Q t y) 0‖ ≤ A y) →
      ∀ T : ℝ, 0 ≤ T → (∀ m, 1 ≤ m → m ≤ S.j →
        (∑ y, Real.exp (-(csp / 8) * siteDist x y) *
          ‖S.D.pred S.V y - S.D.pred S.V x‖) ^ (4 - m) ≤ T) →
      ∀ Z : ℝ, 1 ≤ Z → ∑ y, Real.exp (-(csp / 24) * siteDist x y) * A y ≤ Z →
      |iteratedFDeriv ℝ S.j (fun t => normalizedExtension
        (remainder S.D.incoming.K S.D.incoming.U) (Q t)) 0 (fun l => Pi.single l 1)| ≤
          CR * T * Z ^ 3) :
    |iteratedFDeriv ℝ S.j (fun t => energy S.D S.V S.E (S.path t)) 0
        (fun l => Pi.single l 1)| ≤
      (CR * max 1 (2 * cs * Real.exp (60 * κ) * Me2) ^ 3 *
          max 1 (cs * Real.exp (302 * κ) * Me3) ^ 3 + Aq) * s ^ (4 - S.j) +
        |(2 * S.D.b)⁻¹ * iteratedFDeriv ℝ S.j (fun t => area x (S.path t)) 0
          (fun l => Pi.single l 1)| := by
  set CS := 2 * cs * Real.exp (60 * κ) * Me2 with hCS
  set Z := max 1 (cs * Real.exp (302 * κ) * Me3) with hZ
  set Q : (Fin S.j → ℝ) → S.g.X → Amb (d+1) :=
    fun t y => spin S.D S.V S.E y (S.path t) with hQdef
  have hj3 := S.hj
  have hj1 : 1 ≤ S.j := by
    have := l₀.isLt
    omega
  have hQ0 (y : S.g.X) : Q 0 y = S.D.pred S.V y := by
    change spin S.D S.V S.E y (S.path 0) = _
    rw [S.path_zero]
    exact spin_base S.D S.V S.E S.hE y
  have hQs' : ContDiffAt ℝ 3 Q 0 := contDiffAt_pi.mpr fun y => (hspin y).smooth
  have hF' : ContDiffAt ℝ 3 (normalizedExtension (remainder S.D.incoming.K S.D.incoming.U))
      (Q 0) := by
    rwa [show Q 0 = fun y => S.D.pred S.V y from funext hQ0]
  have hrem : ContDiffAt ℝ 3 (fun t => normalizedExtension
      (remainder S.D.incoming.K S.D.incoming.U) (Q t)) 0 := hF'.comp 0 hQs'
  have hind : ∀ y, y ≠ x → ∀ᶠ t in 𝓝 0, Q t y = Q (Function.update t l₀ 0) y :=
    fun y hy => Eventually.of_forall fun t =>
      spin_congr S.D S.V S.E (S.path_update_coarse hl t).symm
        (S.path_update_fine hl t hy).symm
  have hchord := chord_sum S hg hκ hs hcs h30 hx hpdir hMe2
  have hT (m : ℕ) (_ : 1 ≤ m) (hm : m ≤ S.j) :
      (∑ y, Real.exp (-(csp / 8) * siteDist x y) *
        ‖S.D.pred S.V y - S.D.pred S.V x‖) ^ (4 - m) ≤ max 1 CS ^ 3 * s ^ (4 - S.j) := by
    have h0 : 0 ≤ ∑ y, Real.exp (-(csp / 8) * siteDist x y) *
        ‖S.D.pred S.V y - S.D.pred S.V x‖ :=
      Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have h1 : ∑ y, Real.exp (-(csp / 8) * siteDist x y) *
        ‖S.D.pred S.V y - S.D.pred S.V x‖ ≤ max 1 CS * s :=
      hchord.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)
    refine (pow_le_pow_left₀ h0 h1 _).trans ?_
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) (by omega))
      (pow_le_pow_of_le_one hs.le hs1 (by omega)) (pow_nonneg hs.le _)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hZsum : ∑ y, Real.exp (-(csp / 24) * siteDist x y) *
      (cs * S.om (S.g.index y) ^ 151) ≤ Z := by
    have hm := weighted_mass (β := csp/24) hg hκ 151 (by push_cast; linarith) x (Me := Me3)
      (by rwa [show -(csp / 24 / 2) = -(csp/48) by ring])
    rw [show 2 * ((151 : ℕ) : ℝ) * κ = 302 * κ by push_cast; ring, hx] at hm
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm hcs).trans_eq (by ring))
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun y _ => by unfold Setup.om; ring).le
  have hbR := hR Q hQ0 hF' hQs' hind (fun y => cs * S.om (S.g.index y) ^ 151)
    (fun y k _ hk => (hspin y).norm_le k (hk.trans hj3))
    (max 1 CS ^ 3 * s ^ (4 - S.j))
    (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (pow_nonneg hs.le _))
    hT Z (le_max_left _ _) hZsum
  have hsplit' := jet_split S hl hx hQs hsm hsplit hrem (hquart.smooth hs) harea
  have hbQ : |iteratedFDeriv ℝ S.j (fun t => obs S.D S.V S.E S.X (S.path t) +
      ∑ y, ∑ y', if y = x ∨ y' = x then
        S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) else 0) 0
      (fun l => Pi.single l 1)| ≤ Aq * s ^ (4 - S.j) := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_eq_one (fun i _ => by simp [Pi.norm_single]), mul_one]
    exact hquart.jet_le hs hj3 (hj3.trans (by norm_num))
  rw [hsplit']
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans ((add_le_add hbR hbQ).trans_eq ?_)
  ring

end SigmaModel.GradTaylorJetsZero
