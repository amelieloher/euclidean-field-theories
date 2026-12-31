module

public import YMFlow.Lib.Critical.Critical10

/-!
# l.polygen, helper: the part `ℳ̇·(𝒟𝒟*)ᵀ` of `ℳ̇𝒦`

`Σ_e ℳ̇(t)(x,e)(𝒟𝒟*(t)(e'',e))ᵀ = Σ_{z ∈ ∂e''} div(x,z)𝒟(t)(e'',z)ᵀ` with
`div(x,z) = Σ_{e ∋ z} ℳ̇(t)(x,e)𝒟(t)(e,z)`, a sum of eight terms `±E(Rt)P(p,q)(t)`. So the coefficients are
`(d(x,y'',-θ'') - d(x,x'',θ''))Aⁿ` with an explicit scalar `d`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.PolyGen

open YMFlow YMFlow.LocalTerms

variable {N : ℕ}

theorem EP_mul_Ex (X : Lie N) (r p q s t : ℝ) : Lib.Critical.EP X r p q t * Lib.SUChart.Ex X (s * t) = Lib.Critical.EP X (r + s) p q t := by
  simp only [Lib.Critical.EP]
  rw [mul_assoc, ← (Lib.Critical.commute_Ex_Pf X _ _ _ _).eq, ← mul_assoc, ← Lib.SUChart.Ex_add, add_mul]

theorem sum_Sx {M : Type*} [AddCommMonoid M] (z : Pt ℤ) (g : Link ℤ → M) :
    ∑ e ∈ Lib.Misc.sL z, g e = ∑ i : Dir, (g (z, i) + g (z - unit i, i)) := by
  have h1 : ∀ i ∈ (Finset.univ : Finset Dir), ∀ j ∈ (Finset.univ : Finset Dir),
      ((z, i) : Link ℤ) = (z, j) → i = j := fun i _ j _ h => (Prod.mk.inj h).2
  have h2 : ∀ i ∈ (Finset.univ : Finset Dir), ∀ j ∈ (Finset.univ : Finset Dir),
      ((z - unit i, i) : Link ℤ) = (z - unit j, j) → i = j := fun i _ j _ h => (Prod.mk.inj h).2
  have hd : Disjoint (Finset.univ.image fun i : Dir => ((z, i) : Link ℤ))
      (Finset.univ.image fun i : Dir => ((z - unit i, i) : Link ℤ)) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf hf'
    obtain ⟨i, rfl⟩ := hf
    obtain ⟨j, hj⟩ := hf'
    exact Lib.Misc.unit_ne_zero j (sub_eq_self.1 (Prod.mk.inj hj).1)
  unfold Lib.Misc.sL
  rw [Finset.sum_union hd, Finset.sum_image h1, Finset.sum_image h2, Finset.sum_add_distrib]

/-- `div(x,z)E(st)`: the eight terms `±E(Rt)P(p,q)(t)`. -/
def dvt (X : Lie N) (x z : Pt ℤ) (s : ℝ) : ℝ → LieEnd N := fun t =>
  ∑ i : Dir, (Lib.Critical.EP X (Lib.Critical.rr x (z - unit i, i) + Lib.Taylor.theta (z - unit i, i) + s) (Lib.Critical.pp x (z - unit i, i))
    (Lib.Critical.qq x (z - unit i, i)) t - Lib.Critical.EP X (Lib.Critical.rr x (z, i) + -Lib.Taylor.theta (z, i) + s) (Lib.Critical.pp x (z, i)) (Lib.Critical.qq x (z, i)) t)

/-- The coefficient of `Aⁿ` in `div(x,z)E(st)`. -/
def dsc (n : ℕ) (x z : Pt ℤ) (s : ℝ) : ℝ :=
  ∑ i : Dir, (Lib.Critical.ec (Lib.Critical.rr x (z - unit i, i) + Lib.Taylor.theta (z - unit i, i) + s) (Lib.Critical.pp x (z - unit i, i))
    (Lib.Critical.qq x (z - unit i, i)) n - Lib.Critical.ec (Lib.Critical.rr x (z, i) + -Lib.Taylor.theta (z, i) + s) (Lib.Critical.pp x (z, i)) (Lib.Critical.qq x (z, i)) n)

theorem div_mul_Ex (X : Lie N) (t : ℝ) (x z : Pt ℤ) (s : ℝ) :
    (∑ e ∈ Lib.Misc.sL z, Lib.Critical.Mt X t x e * Lib.Taylor.Dm X t e z) * Lib.SUChart.Ex X (s * t) = dvt X x z s t := by
  rw [sum_Sx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Lib.Taylor.Dm X t ((z, i) : Link ℤ) z = -Lib.SUChart.Ex X (-Lib.Taylor.theta (z, i) * t) := Lib.Critical.Dm_src X t (z, i)
  have h2 : Lib.Taylor.Dm X t ((z - unit i, i) : Link ℤ) z = Lib.SUChart.Ex X (Lib.Taylor.theta (z - unit i, i) * t) := by
    have h := Lib.Critical.Dm_tgt X t ((z - unit i, i) : Link ℤ)
    rwa [show Link.tgt ((z - unit i, i) : Link ℤ) = z by simp [Link.tgt]] at h
  rw [h1, h2, Lib.Critical.Mt_eq, Lib.Critical.Mt_eq, EP_mul_Ex, Matrix.mul_neg, EP_mul_Ex, add_mul, neg_mul, EP_mul_Ex, EP_mul_Ex,
    neg_add_eq_sub]
  rfl

theorem smoothM_dvt (X : Lie N) (x z : Pt ℤ) (s : ℝ) : Lib.Taylor.SmoothM (dvt X x z s) :=
  Lib.Taylor.SmoothM.sum _ fun _ _ => (Lib.Critical.smoothM_EP X _ _ _).sub' (Lib.Critical.smoothM_EP X _ _ _)

theorem tcM_dvt (X : Lie N) (x z : Pt ℤ) (s : ℝ) {n : ℕ} (hn : n ≤ 2) :
    Lib.Taylor.tcM n (dvt X x z s) = dsc n x z s • adMat X ^ n := by
  unfold dvt
  rw [Lib.Taylor.tcM_sum _ (fun i _ => (Lib.Critical.smoothM_EP X _ _ _).sub' (Lib.Critical.smoothM_EP X _ _ _)) hn, dsc, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lib.Taylor.tcM_sub' (Lib.Critical.smoothM_EP X _ _ _) (Lib.Critical.smoothM_EP X _ _ _) hn, Lib.Critical.tcM_EP' X _ _ _ hn, Lib.Critical.tcM_EP' X _ _ _ hn, sub_smul]

theorem sum_MDD (X : Lie N) (t : ℝ) (x : Pt ℤ) (e'' : Link ℤ) :
    ∑ e ∈ Lib.Misc.sL e''.1 ∪ Lib.Misc.sL e''.tgt, Lib.Critical.Mt X t x e * (Lib.Taylor.DDt X t e'' e).transpose =
      dvt X x e''.tgt (-Lib.Taylor.theta e'') t - dvt X x e''.1 (Lib.Taylor.theta e'') t := by
  have hT : ∀ e, (Lib.Taylor.DDt X t e'' e).transpose =
      ∑ z ∈ ({e''.1, e''.tgt} : Finset (Pt ℤ)), Lib.Taylor.Dm X t e z * (Lib.Taylor.Dm X t e'' z).transpose := by
    intro e
    unfold Lib.Taylor.DDt
    rw [Matrix.transpose_sum]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hz : ∀ z, Lib.Misc.sL z ⊆ Lib.Misc.sL e''.1 ∪ Lib.Misc.sL e''.tgt →
      ∑ e ∈ Lib.Misc.sL e''.1 ∪ Lib.Misc.sL e''.tgt, Lib.Critical.Mt X t x e * (Lib.Taylor.Dm X t e z * (Lib.Taylor.Dm X t e'' z).transpose) =
        (∑ e ∈ Lib.Misc.sL z, Lib.Critical.Mt X t x e * Lib.Taylor.Dm X t e z) * (Lib.Taylor.Dm X t e'' z).transpose := by
    intro z hsub
    rw [Finset.sum_mul, Finset.sum_subset hsub fun e _ he => by rw [Lib.Taylor.Dm_eq_zero X t he]; simp]
    simp only [Matrix.mul_assoc]
  simp only [hT, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_pair (Lib.Torus.tgt_ne e'').symm, hz _ Finset.subset_union_left,
    hz _ Finset.subset_union_right]
  have e1 : (Lib.Taylor.Dm X t e'' e''.1).transpose = -Lib.SUChart.Ex X (Lib.Taylor.theta e'' * t) := by
    rw [Lib.Critical.Dm_src, Matrix.transpose_neg, Lib.SUChart.Ex_transpose, show -(-Lib.Taylor.theta e'' * t) = Lib.Taylor.theta e'' * t by ring]
  have e2 : (Lib.Taylor.Dm X t e'' e''.tgt).transpose = Lib.SUChart.Ex X (-Lib.Taylor.theta e'' * t) := by
    rw [Lib.Critical.Dm_tgt, Lib.SUChart.Ex_transpose, show -(Lib.Taylor.theta e'' * t) = -Lib.Taylor.theta e'' * t by ring]
  rw [e1, e2, Matrix.mul_neg, div_mul_Ex, div_mul_Ex]
  abel

/-- **The `𝒟𝒟*` part of `ℳ̇𝒦`.** -/
theorem MD_eq (X : Lie N) (n : Fin 3) (x : Pt ℤ) (e'' : Link ℤ) :
    (MdotKer X).mul (Lib.Critical.DDk X) n x e'' =
      (dsc n x e''.tgt (-Lib.Taylor.theta e'') - dsc n x e''.1 (Lib.Taylor.theta e'')) • adMat X ^ (n : ℕ) := by
  have hn : (n : ℕ) ≤ 2 := by omega
  rw [Lib.Taylor.mul_eq_tcM (MdotKer X) (Lib.Critical.DDk X) x e'' (fun t e => Lib.Critical.Mt X t x e) (fun t e => (Lib.Taylor.DDt X t e'' e).transpose)
    (Lib.Misc.sL e''.1 ∪ Lib.Misc.sL e''.tgt) (fun n e => Lib.Critical.MdotKer_tcM X n x e) (fun n e => rfl) (fun e => Lib.Critical.smoothM_Mt X x e)
    (fun e => (Lib.Taylor.smoothM_DDt X e'' e).transpose)
    (fun e he => Or.inr fun t => by rw [Lib.Critical.DDt_zero X t he, Matrix.transpose_zero]) n]
  simp only [sum_MDD]
  rw [Lib.Taylor.tcM_sub' (smoothM_dvt X x _ _) (smoothM_dvt X x _ _) hn, tcM_dvt X x _ _ hn, tcM_dvt X x _ _ hn, sub_smul]

end YMFlow.M3.Proofs.PolyGen
