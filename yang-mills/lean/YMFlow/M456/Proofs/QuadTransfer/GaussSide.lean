module

public import YMFlow.M456.Proofs.QuadTransfer.Gram
public import YMFlow.M456.Statements.Restrict
public import YMFlow.Lib.Poly.Poly01

/-!
# l.quadtransfer: the Gaussian side on the box

For `𝔪` supported in the internal links of `Y_R`, `𝔮 = 𝒲₀^*𝔪𝒲₀` and all the series of x.gaussianenergy for `𝔮` are
finite sums over `boxLinks R`: `W0conj_eq`, `lmatApply_q`; `𝔮` is symmetric, supported in `Y_R` and vanishes on
gradients (`curl ∇ = 0`). The Gaussian variables are `γ_{p,b} = ⟨f_{p,u_b}, A⟩` (`gv`) and
`(𝒲₀A)_{f,b} = Σ_s ε_s γ_{p_s,b}` (`gw`, `gw_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow

variable {N : ℕ}

theorem tsum_box1 {R : ℕ} (F : Link ℤ → ℝ) (hF : ∀ e, ¬ InBox R e → F e = 0) :
    ∑' e, F e = ∑ e ∈ boxLinks R, F e :=
  tsum_eq_sum fun e he => hF e fun h => he (mem_boxLinks.2 h)

theorem tsum_box {R : ℕ} (F : Link ℤ × LieIdx N → ℝ) (hF : ∀ y, ¬ InBox R y.1 → F y = 0) :
    ∑' y, F y = ∑ e ∈ boxLinks R, ∑ b, F (e, b) := by
  rw [tsum_eq_sum (s := boxLinks R ×ˢ Finset.univ) fun y hy =>
    hF y fun h => hy (Finset.mem_product.2 ⟨mem_boxLinks.2 h, Finset.mem_univ _⟩), Finset.sum_product]

theorem inBox_links {R : ℕ} {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (k : Fin 4) : InBox R (p.links k) :=
  ⟨(hp k).1, (hp k).2⟩

theorem curlTest_eq_zero {R : ℕ} {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) {e : Link ℤ} (he : ¬ InBox R e) :
    curlTest p e = 0 :=
  YMFlow.Lib.Torus.curlTest_support p e (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk
    exact he (hk ▸ inBox_links hp k))

theorem wco_eq (hT : Sixth.TreeClaims N) (x : Link ℤ × LieIdx N) (e : Link ℤ) : wco x e = W0Kern x.1 e :=
  (hT.2 x.1 e).symm

theorem W0Kern_eq_zero (hT : Sixth.TreeClaims N) {R : ℕ} {f e : Link ℤ} (hf : InBox R f) (he : ¬ InBox R e) :
    W0Kern f e = 0 := by
  rw [hT.2 f e]
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  rw [curlTest_eq_zero (plaqWithin_of_mem hf hs) he, mul_zero]

theorem finset_sum_list_sum {β γ : Type} (S : Finset γ) (l : List β) (F : β → γ → ℝ) :
    ∑ e ∈ S, (l.map fun s => F s e).sum = (l.map fun s => ∑ e ∈ S, F s e).sum := by
  induction l with
  | nil => simp
  | cons s l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- `γ_{p,b}(A) = ⟨f_{p,u_b}, A⟩`. -/
def gv (p : Plaq ℤ) (b : LieIdx N) (A : Field ℤ (Lie N)) : ℝ := lieInner (testField p (lieBasis N b)) A

theorem gv_eq {R : ℕ} {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (b : LieIdx N) (A : Field ℤ (Lie N)) :
    gv p b A = ∑ e ∈ boxLinks R, curlTest p e * coordOf A (e, b) := by
  rw [gv, lieInner]
  have : ∀ e, inner ℝ (testField p (lieBasis N b) e) (A e) = curlTest p e * coordOf A (e, b) := fun e => by
    rw [testField, real_inner_smul_left]; rfl
  simp_rw [this]
  exact tsum_box1 _ fun e he => by rw [curlTest_eq_zero hp he, zero_mul]

/-- `(𝒲₀A)_{f,b}`. -/
def gw (R : ℕ) (f : Link ℤ) (b : LieIdx N) (A : Field ℤ (Lie N)) : ℝ :=
  ∑ e ∈ boxLinks R, W0Kern f e * coordOf A (e, b)

theorem gw_eq (hT : Sixth.TreeClaims N) {R : ℕ} {f : Link ℤ} (hf : InBox R f) (b : LieIdx N)
    (A : Field ℤ (Lie N)) : gw R f b A = ((stepsOf f).map fun s => (s.2 : ℝ) * gv s.1 b A).sum := by
  rw [gw]
  have h1 : ∀ e, W0Kern f e * coordOf A (e, b) =
      ((stepsOf f).map fun s => (s.2 : ℝ) * (curlTest s.1 e * coordOf A (e, b))).sum := fun e => by
    rw [hT.2 f e, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun s _ => by ring)
  simp_rw [h1]
  rw [finset_sum_list_sum]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  rw [← Finset.mul_sum, gv_eq (plaqWithin_of_mem hf hs)]

/-- **`𝒲₀^*𝔪𝒲₀` on the box.** -/
theorem W0conj_eq {R : ℕ} {m : LMat N} (hm : m.SupportedIn R) (x y : Link ℤ × LieIdx N) :
    W0conj m x y = ∑ f ∈ boxLinks R, ∑ f' ∈ boxLinks R,
      W0Kern f x.1 * m (f, x.2) (f', y.2) * W0Kern f' y.1 := by
  rw [W0conj, tsum_eq_sum (s := boxLinks R ×ˢ boxLinks R) fun ff hff => ?_, Finset.sum_product]
  by_contra hne
  have h1 : m (ff.1, x.2) (ff.2, y.2) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero, zero_mul])
  obtain ⟨ha, hb⟩ := hm _ _ h1
  exact hff (Finset.mem_product.2 ⟨mem_boxLinks.2 ha, mem_boxLinks.2 hb⟩)

theorem W0conj_supportedIn (hT : Sixth.TreeClaims N) {R : ℕ} {m : LMat N} (hm : m.SupportedIn R) :
    (W0conj m).SupportedIn R := by
  intro x y hxy
  rw [W0conj_eq hm] at hxy
  by_contra hb
  apply hxy
  rcases not_and_or.1 hb with h | h
  · exact Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun f' _ => by
      rw [W0Kern_eq_zero hT (mem_boxLinks.1 hf) h, zero_mul, zero_mul]
  · exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun f' hf' => by
      rw [W0Kern_eq_zero hT (mem_boxLinks.1 hf') h, mul_zero]

theorem W0conj_isSymm {R : ℕ} {m : LMat N} (hm : m.SupportedIn R) (hs : m.IsSymm) : (W0conj m).IsSymm := by
  intro x y
  rw [W0conj_eq hm, W0conj_eq hm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
  rw [hs]; ring

/-- `Σ_{e ∈ Y_R} w(f, e) (∇φ)_e = Σ_s ε_s (curl ∇φ)(p_s) = 0`. -/
theorem sum_W0Kern_grad (hT : Sixth.TreeClaims N) {R : ℕ} {f : Link ℤ} (hf : InBox R f) (φ : Pt ℤ →₀ ℝ) :
    ∑ e ∈ boxLinks R, W0Kern f e * gradFin φ e = 0 := by
  have h1 : ∀ e, W0Kern f e * gradFin φ e =
      ((stepsOf f).map fun s => (s.2 : ℝ) * (curlTest s.1 e * gradFin φ e)).sum := fun e => by
    rw [hT.2 f e, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun s _ => by ring)
  simp_rw [h1]
  rw [finset_sum_list_sum]
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  rw [← Finset.mul_sum]
  have hp := plaqWithin_of_mem hf hs
  have h2 : ∑ e ∈ boxLinks R, curlTest s.1 e * gradFin φ e = ∑' e, curlTest s.1 e * gradFin φ e :=
    (tsum_box1 _ fun e he => by rw [curlTest_eq_zero hp he, zero_mul]).symm
  rw [h2, YMFlow.Lib.Torus.tsum_curlTest_mul]
  have h3 : ∑ k : Fin 4, plaqSign k * gradFin φ (s.1.links k) = curl (grad (⇑φ)) s.1 := by
    rw [YMFlow.Lib.Torus.curl_eq_sum]
    simp only [gradFin_apply]
  rw [h3, YMFlow.Lib.Poly.curl_grad', mul_zero]

theorem W0conj_vanishesOnGrad (hT : Sixth.TreeClaims N) {R : ℕ} {m : LMat N} (hm : m.SupportedIn R) :
    (W0conj m).VanishesOnGrad := by
  intro φ x α'
  have hsup := W0conj_supportedIn hT hm
  rw [tsum_box1 (R := R) (fun e => W0conj m x (e, α') * gradFin φ e) fun e he => by
    rw [show W0conj m x (e, α') = 0 from by_contra fun h => he (hsup _ _ h).2, zero_mul]]
  simp_rw [W0conj_eq hm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f' hf' => ?_
  have h := sum_W0Kern_grad hT (mem_boxLinks.1 hf') φ
  calc ∑ e ∈ boxLinks R, W0Kern f x.1 * m (f, x.2) (f', α') * W0Kern f' e * gradFin φ e
      = W0Kern f x.1 * m (f, x.2) (f', α') * ∑ e ∈ boxLinks R, W0Kern f' e * gradFin φ e := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-- **`(𝔮A)_x` on the box.** -/
theorem lmatApply_q (hT : Sixth.TreeClaims N) {R : ℕ} {m : LMat N} (hm : m.SupportedIn R)
    (A : Field ℤ (Lie N)) (x : Link ℤ × LieIdx N) :
    lmatApply (W0conj m) A x = ∑ f ∈ boxLinks R, ∑ f' ∈ boxLinks R, ∑ b,
      W0Kern f x.1 * m (f, x.2) (f', b) * gw R f' b A := by
  have hsup := W0conj_supportedIn hT hm
  rw [lmatApply, tsum_box (R := R) (fun y => W0conj m x y * coordOf A y) fun y hy => by
    rw [show W0conj m x y = 0 from by_contra fun h => hy (hsup _ _ h).2, zero_mul]]
  have perm : ∀ T : Link ℤ → LieIdx N → Link ℤ → Link ℤ → ℝ,
      ∑ e ∈ boxLinks R, ∑ b, ∑ f ∈ boxLinks R, ∑ f' ∈ boxLinks R, T e b f f' =
        ∑ f ∈ boxLinks R, ∑ f' ∈ boxLinks R, ∑ b, ∑ e ∈ boxLinks R, T e b f f' := fun T =>
    calc _ = ∑ e ∈ boxLinks R, ∑ f ∈ boxLinks R, ∑ b, ∑ f' ∈ boxLinks R, T e b f f' :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ f ∈ boxLinks R, ∑ e ∈ boxLinks R, ∑ b, ∑ f' ∈ boxLinks R, T e b f f' := Finset.sum_comm
      _ = ∑ f ∈ boxLinks R, ∑ e ∈ boxLinks R, ∑ f' ∈ boxLinks R, ∑ b, T e b f f' :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ f ∈ boxLinks R, ∑ f' ∈ boxLinks R, ∑ e ∈ boxLinks R, ∑ b, T e b f f' :=
          Finset.sum_congr rfl fun f _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => Finset.sum_comm
  simp_rw [W0conj_eq hm, Finset.sum_mul]
  rw [perm]
  simp_rw [gw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring

theorem lmatApply_q_eq_zero (hT : Sixth.TreeClaims N) {R : ℕ} {m : LMat N} (hm : m.SupportedIn R)
    (A : Field ℤ (Lie N)) {x : Link ℤ × LieIdx N} (hx : ¬ InBox R x.1) : lmatApply (W0conj m) A x = 0 := by
  rw [lmatApply_q hT hm]
  exact Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun f' _ => Finset.sum_eq_zero fun b _ => by
    rw [W0Kern_eq_zero hT (mem_boxLinks.1 hf) hx, zero_mul, zero_mul]

end YMFlow.M456.Proofs.QuadTransfer
