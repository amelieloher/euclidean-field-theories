module

public import SigmaModel.Proofs.Pin.RotationSource.Kernel
public import SigmaModel.Proofs.Pin.RotationSource.Chart

/-! Common data and numerical budgets for the affine rotation sources,
L4413–L4428 and L4495–L4502. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open LiftSource Bg

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- A common compact two-jet bound for all local multipliers. -/
structure MultiplierBound (n : ℕ) (M : ℝ) : Prop where
  one : 1 ≤ M
  input : ∀ (e : Sph n) (u v : Amb n), ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 →
    ∀ τ j b, LiftFlatScore.JetAt 2 (inputMultiplier τ j b) (e,u,v) M
  output : ∀ (e : Sph n) (u v : Amb n), ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 →
    ∀ τ j, LiftFlatScore.JetAt 2 (outputMultiplier τ j) (e,u,v) M
  vertical : ∀ (e : Sph n) (u v : Amb n), ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 →
    ∀ τ ρ, LiftFlatScore.JetAt 2 (verticalMultiplier τ ρ) (e,u,v) M

theorem multiplier_bound (n : ℕ) : ∃ M : ℝ, MultiplierBound n M := by
  obtain ⟨A,hA,h₁⟩ := multiplier_jets
    (fun k : RotPlane n × Fin n × Bool => inputMultiplier k.1 k.2.1 k.2.2)
    (fun e u v hu hv k => inputMultiplier_smooth e hu hv _ _ _)
  obtain ⟨B,hB,h₂⟩ := multiplier_jets
    (fun k : RotPlane n × Fin n => outputMultiplier k.1 k.2)
    (fun e u v hu _ k => outputMultiplier_smooth e (v := v) hu _ _)
  obtain ⟨C,hC,h₃⟩ := multiplier_jets
    (fun k : RotPlane n × RotPlane n => verticalMultiplier k.1 k.2)
    (fun e u v hu _ k => verticalMultiplier_smooth e (v := v) hu _ _)
  refine ⟨A+B+C, ⟨by linarith, ?_, ?_, ?_⟩⟩
  · intro e u v hu hv τ j b
    exact (h₁ e u v hu hv (τ,j,b)).mono (by linarith)
  · intro e u v hu hv τ j
    exact (h₂ e u v hu hv (τ,j)).mono (by linarith)
  · intro e u v hu hv τ ρ
    exact (h₃ e u v hu hv (τ,ρ)).mono (by linarith)

/-- All estimates used repeatedly at a fixed step and pole. -/
structure SourceData (D : LiftStepData n L) (e : Sph n) (a B E M : ℝ) where
  kernel : KernelModel D e a B E
  box : BoxReady D
  rate : 0 < a
  bound : 1 ≤ B
  error : 0 ≤ E
  multiplier : MultiplierBound n M

namespace SourceData

variable {D : LiftStepData n L} {e : Sph n} {a B E M : ℝ}
    (H : SourceData D e a B E M)

abbrev g (_H : SourceData D e a B E M) := spinNoise D.strength
abbrev R (_H : SourceData D e a B E M) := Real.log D.strength ^ 55

/-- The local multiplier bound including its finite number of arguments. -/
def localBound (n : ℕ) (M : ℝ) : ℝ := M * (n + 1 : ℝ)^2 * (1 + 2*n)

abbrev localB (_H : SourceData D e a B E M) := localBound n M

/-- A common numerical budget for the estimates on the closed comparison box. -/
def T := 2 + B + E + H.localB + H.R + Fintype.card (RotPlane n) +
    Fintype.card (Arg D)

theorem T_bounds :
    1 ≤ H.T ∧ B ≤ H.T ∧ E ≤ H.T ∧ H.localB ≤ H.T ∧ H.R ≤ H.T ∧
      (Fintype.card (RotPlane n) : ℝ) ≤ H.T ∧ (Fintype.card (Arg D) : ℝ) ≤ H.T := by
  have hR : 1 ≤ H.R := one_le_pow₀ H.box.ready.hs
  have hM := H.multiplier.one
  have hlocal : 0 ≤ H.localB := by unfold localB localBound; positivity
  unfold T
  have hB := H.bound
  have hE := H.error
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card (RotPlane n))
  have hc := Nat.cast_nonneg (α := ℝ) (Fintype.card (Arg D))
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith⟩

theorem localB_one : 1 ≤ H.localB := by
  have hM := H.multiplier.one
  unfold localB localBound
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem R_one : 1 ≤ H.R := one_le_pow₀ H.box.ready.hs

theorem norm_box {p : D.CommonCoords} (hp : p ∈ D.commonBox 55) : ‖p‖ ≤ H.R :=
  LiftVelocity.box_norm D H.box.ready.hs hp

theorem kernel_error (x : FineLabel D) (α : CoarseLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    |D.uncut (D.commonRead e p).1 (D.commonRead e p).2 x α -
      (H.kernel.affine x α).eval H.g (args D p)| ≤ 2 * H.T^3 * H.g^2 := by
  have h := H.kernel.value_error H.rate.le H.error H.box.noise_pos.le H.box.noise_le_one
    H.R H.R_one x α p hp (H.norm_box hp)
  obtain ⟨hT,hB,hE,_,hR,_,_⟩ := H.T_bounds
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h₁ : B*H.R^2 ≤ H.T^3 := by
    calc
      _ ≤ H.T*H.T^2 := mul_le_mul hB (pow_le_pow_left₀ (by linarith [H.R_one]) hR 2)
        (by positivity) (by linarith)
      _ = _ := by ring
  linarith [le_self_pow₀ hT (by decide : 3 ≠ 0)]

theorem local_error (F : Amb n × (Amb n × Amb n) → ℝ)
    (hf : ∀ u v : Amb n, ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 → LiftFlatScore.JetAt 2 F (e,u,v) M)
    (sel : Fin n ⊕ Fin n → Arg D) (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    |localScalar F e (H.g • (args D p ∘ sel)) -
      (localAffine D F e sel).eval H.g (args D p)| ≤ H.T^3 * H.g^2 := by
  have h := localAffine_error D F e M H.multiplier.one hf sel H.g H.R
    H.box.noise_pos.le H.R_one H.box.local_small p (H.norm_box hp)
  obtain ⟨hT,_,_,hL,hR,_,_⟩ := H.T_bounds
  have hM := H.multiplier.one
  have hMB : M * (n + 1 : ℝ)^2 ≤ H.localB := by
    unfold localB localBound
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc
    _ ≤ M * (n + 1 : ℝ)^2 * H.g^2 * H.R^2 := h
    _ = (M * (n + 1 : ℝ)^2 * H.R^2) * H.g^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      calc
        _ ≤ H.T * H.T^2 := mul_le_mul (hMB.trans hL)
          (pow_le_pow_left₀ (by linarith [H.R_one]) hR 2) (by positivity) (by linarith)
        _ = _ := by ring) (sq_nonneg _)

/-- A value approximation of a product of two basic factors. -/
theorem product_error (A C : AffineModel (Arg D)) (f h : ℝ) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55)
    (hA : A.budget (fun _ => 1) ≤ 2*H.T) (hC : C.budget (fun _ => 1) ≤ 2*H.T)
    (hf : |f - A.eval H.g (args D p)| ≤ 2*H.T^3*H.g^2)
    (hh : |h - C.eval H.g (args D p)| ≤ 2*H.T^3*H.g^2) :
    |f*h - (A.mul C).eval H.g (args D p)| ≤ 24*H.T^6*H.g^2 := by
  have hT := H.T_bounds.1
  have hTA : 2*H.T ≤ 2*H.T^3 := by linarith [le_self_pow₀ hT (by decide : 3 ≠ 0)]
  have hlinA := affine_linear_eval_bound D A H.R (2*H.T) H.R_one hA p (H.norm_box hp)
  have hlinC := affine_linear_eval_bound D C H.R (2*H.T) H.R_one hC p (H.norm_box hp)
  have hRT : H.R*(2*H.T) ≤ 2*H.T^3 := by
    calc
      _ ≤ H.T*(2*H.T) := mul_le_mul_of_nonneg_right H.T_bounds.2.2.2.2.1 (by positivity)
      _ ≤ _ := by nlinarith [pow_le_pow_right₀ hT (by decide : 2 ≤ 3)]
  have hv := A.mul_error C H.g (2*H.T^3) f h (args D p)
    H.box.noise_pos.le H.box.noise_le_one (by positivity) hf hh
    (((A.const_le (fun _ => zero_le_one)).trans hA).trans hTA) (hlinA.trans hRT)
    (((C.const_le (fun _ => zero_le_one)).trans hC).trans hTA) (hlinC.trans hRT)
  convert hv using 1
  ring

theorem kernel_unweighted (x : FineLabel D) (α : CoarseLabel D) :
    (H.kernel.affine x α).budget (fun _ => 1) ≤ 2*H.T := by
  refine ((H.kernel.affine x α).budget_mono (fun _ => zero_le_one)
    (weight_one D H.rate.le _)).trans ((H.kernel.affine_budget x α).trans ?_)
  have he : Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr H.rate.le) (sourceDist_nonneg _ _ _ _ _))
  exact (mul_le_of_le_one_right (by linarith [H.bound]) he).trans
    (mul_le_mul_of_nonneg_left H.T_bounds.2.1 (by norm_num))

theorem local_unweighted (F : Amb n × (Amb n × Amb n) → ℝ)
    (hf : ∀ u v : Amb n, ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 → LiftFlatScore.JetAt 2 F (e,u,v) M)
    (sel : Fin n ⊕ Fin n → Arg D) :
    (localAffine D F e sel).budget (fun _ => 1) ≤ 2*H.T := by
  have h := localAffine_budget D F e M H.multiplier.one hf sel (fun _ => 1)
    (fun _ => zero_le_one) 1 le_rfl (fun _ => le_rfl)
  rw [mul_one] at h
  exact h.trans (H.T_bounds.2.2.2.1.trans (by linarith [H.T_bounds.1]))

end SourceData

end

end SigmaModel.PinRotationSource
