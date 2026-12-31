module

public import YMFlow.M456.Statements.Common

/-!
# l.movingmoments: the Gaussian side

For finitely supported test fields `h`, `⟨h, A⟩` is a finite linear combination of the coordinates
`⟨u_a, A_e⟩` of the Gaussian field. From the moments of the coordinates of order two and four
(`E[X_xX_y] = Γ(x,y)` and Wick's formula, hypotheses `hm2`, `hm4` here), the moments of the test functionals:
`E[⟨h,A⟩⟨h',A⟩] = ⟨h, C h'⟩` and Wick's formula for four of them (13:248, 13:295).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow

variable {N : ℕ}

/-! ## Linear combinations of random variables -/

section Lin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type}

/-- The second moment of two finite linear combinations. -/
theorem integral_lin_mul_lin (Y : ι → Ω → ℝ) (T : Finset ι) (w w' : ι → ℝ)
    (hint : ∀ x y, Integrable (fun ω => Y x ω * Y y ω) P) :
    Integrable (fun ω => (∑ x ∈ T, w x * Y x ω) * ∑ y ∈ T, w' y * Y y ω) P ∧
    ∫ ω, (∑ x ∈ T, w x * Y x ω) * (∑ y ∈ T, w' y * Y y ω) ∂P =
      ∑ x ∈ T, ∑ y ∈ T, w x * w' y * ∫ ω, Y x ω * Y y ω ∂P := by
  have e : (fun ω => (∑ x ∈ T, w x * Y x ω) * ∑ y ∈ T, w' y * Y y ω) =
      fun ω => ∑ x ∈ T, ∑ y ∈ T, w x * w' y * (Y x ω * Y y ω) := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (hint x y).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hint x y).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hint x y).const_mul _]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

/-- The product of four finite sums. -/
theorem prod4_expand (T : Finset ι) (a b c d : ι → ℝ) :
    (∑ x ∈ T, a x) * (∑ y ∈ T, b y) * (∑ z ∈ T, c z) * (∑ u ∈ T, d u) =
      ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ T, ∑ u ∈ T, a x * b y * (c z * d u) := by
  rw [mul_assoc, Finset.sum_mul_sum (s := T) (t := T) a b, Finset.sum_mul_sum (s := T) (t := T) c d]
  simp only [Finset.sum_mul_sum]

/-- The fourth moment of four finite linear combinations. -/
theorem integral_lin4 (Y : ι → Ω → ℝ) (T : Finset ι) (w : Fin 4 → ι → ℝ)
    (hint : ∀ x y z u, Integrable (fun ω => Y x ω * Y y ω * Y z ω * Y u ω) P) :
    Integrable (fun ω => ∏ i : Fin 4, ∑ x ∈ T, w i x * Y x ω) P ∧
    ∫ ω, ∏ i : Fin 4, ∑ x ∈ T, w i x * Y x ω ∂P =
      ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ T, ∑ u ∈ T, w 0 x * w 1 y * (w 2 z * w 3 u) *
        ∫ ω, Y x ω * Y y ω * Y z ω * Y u ω ∂P := by
  have e : (fun ω => ∏ i : Fin 4, ∑ x ∈ T, w i x * Y x ω) =
      fun ω => ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ T, ∑ u ∈ T,
        w 0 x * w 1 y * (w 2 z * w 3 u) * (Y x ω * Y y ω * Y z ω * Y u ω) := by
    funext ω
    rw [Fin.prod_univ_four, prod4_expand]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl
      fun y _ => Finset.sum_congr rfl fun u _ => by ring
  have hi : ∀ x y z u, Integrable (fun ω => w 0 x * w 1 y * (w 2 z * w 3 u) *
      (Y x ω * Y y ω * Y z ω * Y u ω)) P := fun x y z u => (hint x y z u).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun u _ => hi x y z u, ?_⟩
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun u _ => hi x y z u]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun u _ => hi x y z u]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun u _ => hi x y z u]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun u _ => hi x y z u]
  exact Finset.sum_congr rfl fun u _ => integral_const_mul _ _

/-- Wick's formula for four linear combinations, from Wick's formula for the variables. -/
theorem sum4_wick (T : Finset ι) (w : Fin 4 → ι → ℝ) (Γ : ι → ι → ℝ) :
    ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ T, ∑ u ∈ T, w 0 x * w 1 y * (w 2 z * w 3 u) *
        (Γ x y * Γ z u + Γ x z * Γ y u + Γ x u * Γ y z) =
      (∑ x ∈ T, ∑ y ∈ T, w 0 x * w 1 y * Γ x y) * (∑ z ∈ T, ∑ u ∈ T, w 2 z * w 3 u * Γ z u) +
      (∑ x ∈ T, ∑ z ∈ T, w 0 x * w 2 z * Γ x z) * (∑ y ∈ T, ∑ u ∈ T, w 1 y * w 3 u * Γ y u) +
      (∑ x ∈ T, ∑ u ∈ T, w 0 x * w 3 u * Γ x u) * (∑ y ∈ T, ∑ z ∈ T, w 1 y * w 2 z * Γ y z) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul_sum]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl
      fun y _ => Finset.sum_congr rfl fun u _ => by ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl
      fun u _ => by ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h : ∀ F : ι → ι → ι → ℝ, ∑ z ∈ T, ∑ y ∈ T, ∑ u ∈ T, F y u z =
        ∑ y ∈ T, ∑ u ∈ T, ∑ z ∈ T, F y u z := by
      intro F
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [h]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl
      fun z _ => by ring

end Lin

/-! ## Test functionals of a Lie field -/

/-- `⟨h, B⟩ = Σ_{e ∈ S} Σ_a ⟨u_a, h_e⟩⟨u_a, B_e⟩` for `h` supported in `S`. -/
theorem lieInner_eq_sum {S : Finset (Link ℤ)} {h : Field ℤ (Lie N)} (hh : ∀ e ∉ S, h e = 0)
    (B : Field ℤ (Lie N)) :
    lieInner h B = ∑ x ∈ S ×ˢ (Finset.univ : Finset (LieIdx N)), coordOf h x * coordOf B x := by
  unfold lieInner
  rw [tsum_eq_sum (s := S) fun e he => by rw [hh e he, inner_zero_left], Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← (lieBasis N).sum_inner_mul_inner (h e) (B e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coordOf, real_inner_comm (h e)]

/-- `⟨h, C h'⟩ = Σ_{e,f ∈ S} C(e,f)⟨h_e, h'_f⟩` for `h`, `h'` supported in `S`. -/
theorem lieInner_act_eq {S : Finset (Link ℤ)} {h h' : Field ℤ (Lie N)} (hh : ∀ e ∉ S, h e = 0)
    (hh' : ∀ e ∉ S, h' e = 0) (Cv : Kern) :
    lieInner h (Cv.act h') = ∑ e ∈ S, ∑ f ∈ S, Cv e f * inner ℝ (h e) (h' f) := by
  unfold lieInner Kern.act
  rw [tsum_eq_sum (s := S) fun e he => by rw [hh e he, inner_zero_left]]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tsum_eq_sum (s := S) fun f hf => by rw [hh' f hf, smul_zero], inner_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [inner_smul_right]

/-- The covariance of the coordinates of a scalar covariance, summed against two fields. -/
theorem sum_scalarCov {S : Finset (Link ℤ)} (h h' : Field ℤ (Lie N)) (Cv : Kern) :
    ∑ x ∈ S ×ˢ (Finset.univ : Finset (LieIdx N)), ∑ y ∈ S ×ˢ (Finset.univ : Finset (LieIdx N)),
        coordOf h x * coordOf h' y * scalarCov Cv x y =
      ∑ e ∈ S, ∑ f ∈ S, Cv e f * inner ℝ (h e) (h' f) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, Finset.sum_product]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  have : ∀ a : LieIdx N, ∑ b : LieIdx N,
      coordOf h (e, a) * coordOf h' (f, b) * scalarCov Cv (e, a) (f, b) =
        Cv e f * (coordOf h (e, a) * coordOf h' (f, a)) := by
    intro a
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [scalarCov, Ne.symm hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp only [scalarCov, if_true]
    ring
  simp only [this]
  rw [← Finset.mul_sum]
  congr 1
  rw [← (lieBasis N).sum_inner_mul_inner (h e) (h' f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coordOf, real_inner_comm (h e)]

section Field

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {Cv : Kern}

/-- `E[⟨h,A⟩⟨h',A⟩] = ⟨h, C h'⟩` for finitely supported `h`, `h'`, from the second moments of the
coordinates. -/
theorem gauss_two {S : Finset (Link ℤ)} {h h' : Field ℤ (Lie N)} (hh : ∀ e ∉ S, h e = 0)
    (hh' : ∀ e ∉ S, h' e = 0)
    (hm2 : ∀ x y : Link ℤ × LieIdx N, Integrable (fun ω => coordOf (A ω) x * coordOf (A ω) y) P ∧
      ∫ ω, coordOf (A ω) x * coordOf (A ω) y ∂P = scalarCov Cv x y) :
    Integrable (fun ω => lieInner h (A ω) * lieInner h' (A ω)) P ∧
    ∫ ω, lieInner h (A ω) * lieInner h' (A ω) ∂P = lieInner h (Cv.act h') := by
  have e : (fun ω => lieInner h (A ω) * lieInner h' (A ω)) = fun ω =>
      (∑ x ∈ S ×ˢ (Finset.univ : Finset (LieIdx N)), coordOf h x * coordOf (A ω) x) *
        ∑ y ∈ S ×ˢ (Finset.univ : Finset (LieIdx N)), coordOf h' y * coordOf (A ω) y := by
    funext ω
    rw [lieInner_eq_sum hh, lieInner_eq_sum hh']
  obtain ⟨hi, hv⟩ := integral_lin_mul_lin (P := P) (fun x ω => coordOf (A ω) x)
    (S ×ˢ (Finset.univ : Finset (LieIdx N))) (coordOf h) (coordOf h') fun x y => (hm2 x y).1
  rw [e]
  refine ⟨hi, ?_⟩
  rw [hv, lieInner_act_eq hh hh', ← sum_scalarCov]
  simp only [fun x y => (hm2 x y).2]

/-- Wick's formula for four finitely supported test functionals, from Wick's formula for the
coordinates. -/
theorem gauss_four {S : Finset (Link ℤ)} {h : Fin 4 → Field ℤ (Lie N)} (hh : ∀ i, ∀ e ∉ S, h i e = 0)
    (hm4 : ∀ x y z u : Link ℤ × LieIdx N,
      Integrable (fun ω => coordOf (A ω) x * coordOf (A ω) y * coordOf (A ω) z * coordOf (A ω) u) P ∧
      ∫ ω, coordOf (A ω) x * coordOf (A ω) y * coordOf (A ω) z * coordOf (A ω) u ∂P =
        scalarCov Cv x y * scalarCov Cv z u + scalarCov Cv x z * scalarCov Cv y u +
          scalarCov Cv x u * scalarCov Cv y z) :
    Integrable (fun ω => ∏ i, lieInner (h i) (A ω)) P ∧
    ∫ ω, ∏ i, lieInner (h i) (A ω) ∂P =
      lieInner (h 0) (Cv.act (h 1)) * lieInner (h 2) (Cv.act (h 3)) +
      lieInner (h 0) (Cv.act (h 2)) * lieInner (h 1) (Cv.act (h 3)) +
      lieInner (h 0) (Cv.act (h 3)) * lieInner (h 1) (Cv.act (h 2)) := by
  set T := S ×ˢ (Finset.univ : Finset (LieIdx N))
  have e : (fun ω => ∏ i, lieInner (h i) (A ω)) = fun ω =>
      ∏ i : Fin 4, ∑ x ∈ T, coordOf (h i) x * coordOf (A ω) x := by
    funext ω
    exact Finset.prod_congr rfl fun i _ => lieInner_eq_sum (hh i) _
  obtain ⟨hi, hv⟩ := integral_lin4 (P := P) (fun x ω => coordOf (A ω) x) T (fun i => coordOf (h i))
    fun x y z u => (hm4 x y z u).1
  rw [e]
  refine ⟨hi, ?_⟩
  rw [hv]
  simp only [fun x y z u => (hm4 x y z u).2]
  rw [sum4_wick T (fun i => coordOf (h i)) (scalarCov Cv), sum_scalarCov, sum_scalarCov, sum_scalarCov, sum_scalarCov, sum_scalarCov,
    sum_scalarCov, lieInner_act_eq (hh 0) (hh 1), lieInner_act_eq (hh 2) (hh 3),
    lieInner_act_eq (hh 0) (hh 2), lieInner_act_eq (hh 1) (hh 3), lieInner_act_eq (hh 0) (hh 3),
    lieInner_act_eq (hh 1) (hh 2)]

end Field

end YMFlow.M456.Proofs.MovingMoments
