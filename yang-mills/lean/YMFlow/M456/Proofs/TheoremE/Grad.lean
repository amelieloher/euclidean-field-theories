module

public import YMFlow.M456.Proofs.TheoremE.Plaq
public import YMFlow.Paper.Defs.Coupling
import YMFlow.Lib.Misc.Misc14

/-!
# Theorem E: the gradient of the plaquette variable, uniform bounds (13:447-451)

For every torus and every plaquette `p`, with constants which depend only on `N`: `‖∂ρ(U(p))‖² ≤ Cρ(U(p))`,
`|Hess ρ(U(p))(B,B)| ≤ CΣ_k‖B(p_k)‖²` over the four links `p_k`, and `|∇∂ρ(U(p))|² ≤ C`. Hence the Hessian
of Wilson's energy is at most `Cβ‖B‖²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- The squares of the components of the pulled back basis vectors add up to the number of components. -/
theorem sum_cmp_basisAt_pull {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (π : κ → ι) :
    ∑ a : HS.VecIdx ι N, HS.vNormSq (fun k : κ => HS.basisAt a (π k)) = Fintype.card (HS.VecIdx κ N) := by
  unfold HS.vNormSq
  rw [Finset.sum_comm]
  have h : ∀ k : κ, ∑ a : HS.VecIdx ι N, ‖HS.basisAt a (π k)‖ ^ 2 = Fintype.card (LieIdx N) := fun k => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (π k)]
    · have : ∀ A : LieIdx N, ‖HS.basisAt (π k, A) (π k)‖ ^ 2 = 1 := fun A => by
        simp [HS.basisAt, (lieBasis N).orthonormal.1 A]
      simp [this]
    · intro e _ he
      exact Finset.sum_eq_zero fun A _ => by simp [HS.basisAt, Pi.single_eq_of_ne he.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, HS.VecIdx, Fintype.card_prod]
  push_cast; ring

/-- The second derivatives of a pull back in the frame: `ΣΣ (R_a R_b (F∘π))² ≤ C`, uniformly in `ι`, `π`. -/
theorem exists_pull_vD2 {κ : Type} [Fintype κ] [DecidableEq κ] {F : (κ → SU N) → ℝ} (hF : HS.IsSmooth F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (π : κ → ι) (U : ι → SU N),
      ∑ a, ∑ b, vD (vD (fun V : ι → SU N => F (fun k => V (π k))) b) a U ^ 2 ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_vD2_bound hF
  set n : ℝ := (Fintype.card (HS.VecIdx κ N) : ℝ) with hn
  refine ⟨n ^ 4 * M ^ 2, by positivity, fun ι _ _ π U => ?_⟩
  set W : κ → SU N := fun k => U (π k)
  set z : HS.VecIdx ι N → κ → Lie N := fun a k => HS.basisAt a (π k) with hz
  have key : ∀ a b, vD (vD (fun V : ι → SU N => F (fun k => V (π k))) b) a U =
      ∑ d, ∑ c, cmp (z a) d * cmp (z b) c * vD (vD F c) d W := fun a b => by
    have e1 : vD (vD (fun V : ι → SU N => F (fun k => V (π k))) b) a U =
        HS.vDeriv (fun V => HS.vDeriv F V (z b)) W (z a) := rfl
    have e2 : (fun V => HS.vDeriv F V (z b)) = fun V => ∑ c, cmp (z b) c * vD F c V :=
      funext fun V => vDeriv_eq_sum hF V (z b)
    rw [e1, e2, vDeriv_sum _ (fun c _ => isSmooth_mul (isSmooth_const _) (isSmooth_vD hF c)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [vDeriv_const_mul (isSmooth_vD hF c), vDeriv_eq_sum (isSmooth_vD hF c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by unfold vD; ring
  have hle : ∀ a b, vD (vD (fun V : ι → SU N => F (fun k => V (π k))) b) a U ^ 2 ≤
      n ^ 2 * M ^ 2 * (HS.vNormSq (z a) * HS.vNormSq (z b)) := fun a b => by
    rw [key a b, ← Fintype.sum_prod_type']
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (HS.VecIdx κ N × HS.VecIdx κ N))
      (fun x => cmp (z a) x.1 * cmp (z b) x.2) (fun x => vD (vD F x.2) x.1 W)
    refine h1.trans ?_
    have h2 : ∑ x : HS.VecIdx κ N × HS.VecIdx κ N, (cmp (z a) x.1 * cmp (z b) x.2) ^ 2 =
        HS.vNormSq (z a) * HS.vNormSq (z b) := by
      rw [vNormSq_eq, vNormSq_eq, Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_pow _ _ _
    have h3 : ∑ x : HS.VecIdx κ N × HS.VecIdx κ N, vD (vD F x.2) x.1 W ^ 2 ≤ n ^ 2 * M ^ 2 := by
      calc ∑ x : HS.VecIdx κ N × HS.VecIdx κ N, vD (vD F x.2) x.1 W ^ 2
          ≤ ∑ _x : HS.VecIdx κ N × HS.VecIdx κ N, M ^ 2 := Finset.sum_le_sum fun x _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _ _ _) 2
        _ = n ^ 2 * M ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, hn]; push_cast; ring
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (Lib.Misc.vNormSq_nonneg _) (Lib.Misc.vNormSq_nonneg _))
  calc ∑ a, ∑ b, vD (vD (fun V : ι → SU N => F (fun k => V (π k))) b) a U ^ 2
      ≤ ∑ a, ∑ b, n ^ 2 * M ^ 2 * (HS.vNormSq (z a) * HS.vNormSq (z b)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b
    _ = n ^ 2 * M ^ 2 * ((∑ a, HS.vNormSq (z a)) * ∑ b, HS.vNormSq (z b)) := by
        rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]
    _ = n ^ 4 * M ^ 2 := by rw [hz, sum_cmp_basisAt_pull π, ← hn]; ring

/-- The plaquette variable `ρ(U(p))`. -/
def rhoP {L : ℕ+} (p : Plaq (Torus L)) (U : Field (Torus L) (SU N)) : ℝ := YMFlow.rho (hol U p)

/-- **The uniform bounds of the plaquette variable.** -/
theorem exists_plaq_bounds (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ+) (p : Plaq (Torus L))
    (U : Field (Torus L) (SU N)),
      (∀ B : Link (Torus L) → Lie N, |HS.vHess (rhoP p) U B| ≤ C * ∑ k, ‖B (p.links k)‖ ^ 2) ∧
      HS.vNormSq (HS.grad (rhoP p) U) ≤ C * rhoP p U ∧
      _root_.YMFlow.M2.HSForm.covDerivSq (HS.grad (rhoP p)) U ≤ C := by
  obtain ⟨C₁, h10, h1⟩ := exists_vHess_bound (isSmooth_rho4 (N := N))
  obtain ⟨C₂, h20, h2⟩ := exists_pull_vD2 (isSmooth_rho4 (N := N))
  have hgr : ∀ (L : ℕ+) (p : Plaq (Torus L)) (U : Field (Torus L) (SU N)),
      HS.vNormSq (HS.grad (rhoP p) U) ≤ 8 * C₁ * rhoP p U := fun L p U => by
    have h := vNormSq_grad_le (isSmooth_rho_hol p) (fun U => (YMFlow.rho_mem_Icc (hol U p)).1)
      (C := 4 * C₁) (by positivity) (fun U B => ?_) U
    · exact h.trans (le_of_eq (by unfold rhoP; ring))
    · refine (h1 (fun k => U (p.links k)) (fun k => B (p.links k))).trans ?_
      have := mul_le_mul_of_nonneg_left (vNormSq_pull_le p.links B) h10
      rw [Fintype.card_fin] at this
      push_cast at this
      linarith
  refine ⟨C₁ + 8 * C₁ + 2 * C₂ + (N : ℝ) ^ 2 * (16 * C₁) + 1, by positivity, fun L p U => ⟨fun B => ?_, ?_, ?_⟩⟩
  · refine (h1 (fun k => U (p.links k)) (fun k => B (p.links k))).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (N : ℝ), mul_nonneg (sq_nonneg (N : ℝ)) h10])
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · refine (hgr L p U).trans (mul_le_mul_of_nonneg_right ?_ (YMFlow.rho_mem_Icc (hol U p)).1)
    nlinarith [sq_nonneg (N : ℝ), mul_nonneg (sq_nonneg (N : ℝ)) h10]
  · have hs : HS.IsSmooth (rhoP (N := N) p) := isSmooth_rho_hol p
    have hxc : ∀ c, xc (HS.grad (rhoP p)) c = vD (rhoP (N := N) p) c := fun c => funext fun V => cmp_grad hs V c
    rw [covDerivSq_eq]
    have hb := h2 (Link (Torus L)) p.links U
    have hq := sum_qf_sq (HS.grad (rhoP p) U)
    have hr := (YMFlow.rho_mem_Icc (hol U p)).2
    have hg : HS.vNormSq (HS.grad (rhoP p) U) ≤ 16 * C₁ :=
      (hgr L p U).trans (by have := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8 * C₁)
                            unfold rhoP; linarith)
    calc ∑ a, ∑ b, (vD (xc (HS.grad (rhoP p)) b) a U + qf (HS.grad (rhoP p) U) a b) ^ 2
        ≤ ∑ a, ∑ b, (2 * vD (vD (rhoP p) b) a U ^ 2 + 2 * qf (HS.grad (rhoP p) U) a b ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            rw [hxc]
            nlinarith [sq_nonneg (vD (vD (rhoP p) b) a U - qf (HS.grad (rhoP p) U) a b)]
      _ = 2 * ∑ a, ∑ b, vD (vD (rhoP p) b) a U ^ 2 + 2 * ∑ a, ∑ b, qf (HS.grad (rhoP p) U) a b ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * C₂ + (N : ℝ) ^ 2 * (16 * C₁) := by
          rw [hq]
          have := mul_le_mul_of_nonneg_left hg (sq_nonneg (N : ℝ))
          have hb' : ∑ a, ∑ b, vD (vD (rhoP (N := N) p) b) a U ^ 2 ≤ C₂ := hb
          linarith
      _ ≤ _ := by linarith

/-- Every link lies on at most `24` pairs of a plaquette and a side: `Σ_p Σ_k g(p_k) ≤ 24 Σ_e g(e)`. -/
theorem sum_plaq_links_le {L : ℕ+} (g : Link (Torus L) → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ p : Plaq (Torus L), ∑ k, g (p.links k) ≤ 24 * ∑ e, g e := by
  have hdir : ∀ (c : Pt (Torus L)) (i : Dir), ∑ x, g (x + c, i) ≤ ∑ e, g e := fun c i => by
    rw [Fintype.sum_equiv (Equiv.addRight c) (fun x => g (x + c, i)) (fun x => g (x, i)) (fun _ => rfl),
      Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (f := fun i => ∑ x, g (x, i))
      (fun i _ => Finset.sum_nonneg fun x _ => hg _) (Finset.mem_univ i)
  have hdir0 : ∀ i : Dir, ∑ x, g (x, i) ≤ ∑ e, g e := fun i => by simpa using hdir 0 i
  rw [Fintype.sum_prod_type_right]
  have hpl : ∀ q : {q : Dir × Dir // q.1 < q.2}, ∑ x, ∑ k, g (Plaq.links (x, q) k) ≤ 4 * ∑ e, g e := fun q => by
    simp only [Fin.sum_univ_four, Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.sum_add_distrib]
    linarith [hdir0 q.1.1, hdir (unit q.1.1) q.1.2, hdir (unit q.1.2) q.1.1, hdir0 q.1.2]
  refine (Finset.sum_le_sum fun q _ => hpl q).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card {q : Dir × Dir // q.1 < q.2} = 6 by decide]
  ring

/-- **Wilson's Hessian** (13:451): `Hess H₀(B,B) ≤ Cβ‖B‖²`. -/
theorem wilson_hess_le {C : ℝ} (hC : 0 ≤ C) {L : ℕ+} (hb : ∀ (p : Plaq (Torus L)) (U : Field (Torus L) (SU N))
      (B : Link (Torus L) → Lie N), |HS.vHess (rhoP p) U B| ≤ C * ∑ k, ‖B (p.links k)‖ ^ 2)
    {β : ℝ} (hβ : 0 ≤ β) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vHess (wilsonEnergy L β) U B ≤ 24 * C * β * HS.vNormSq B := by
  have hs : ∀ p : Plaq (Torus L), HS.IsSmooth (rhoP (N := N) p) := fun p => isSmooth_rho_hol p
  have hS : HS.IsSmooth (fun V => ∑ p : Plaq (Torus L), rhoP (N := N) p V) := isSmooth_sum _ fun p _ => hs p
  have hβS := isSmooth_mul (isSmooth_const β) hS
  have e1 : ∀ V, HS.vDeriv (wilsonEnergy L β) V B = β * ∑ p, HS.vDeriv (rhoP p) V B := fun V => by
    have : wilsonEnergy (N := N) L β = fun V => β * ∑ p, rhoP p V +
      Real.log (∫ V : Field (Torus L) (SU N), Real.exp (-(β * wilsonAction V)) ∂haarField L) := rfl
    rw [this, vDeriv_add hβS (isSmooth_const _), vDeriv_const, add_zero, vDeriv_const_mul hS,
      vDeriv_sum _ fun p _ => hs p]
  have hsm : HS.IsSmooth (wilsonEnergy (N := N) L β) := isSmooth_add hβS (isSmooth_const _)
  have hd : ∀ p : Plaq (Torus L), HS.IsSmooth (fun V => HS.vDeriv (rhoP (N := N) p) V B) := fun p =>
    IsSmooth.vDeriv (hs p) B
  rw [vHess_eq hsm, funext e1, vDeriv_const_mul (isSmooth_sum _ fun p _ => hd p), vDeriv_sum _ fun p _ => hd p]
  have h2 : ∑ p : Plaq (Torus L), HS.vDeriv (fun V => HS.vDeriv (rhoP p) V B) U B ≤
      C * (24 * HS.vNormSq B) := by
    have h3 : ∀ p : Plaq (Torus L), HS.vDeriv (fun V => HS.vDeriv (rhoP p) V B) U B ≤
        C * ∑ k, ‖B (p.links k)‖ ^ 2 := fun p =>
      (vHess_eq (hs p) U B).symm.le.trans ((le_abs_self _).trans (hb p U B))
    have h4 : ∑ p : Plaq (Torus L), ∑ k, ‖B (p.links k)‖ ^ 2 ≤ 24 * HS.vNormSq B :=
      sum_plaq_links_le (fun e => ‖B e‖ ^ 2) fun _ => sq_nonneg _
    refine (Finset.sum_le_sum fun p _ => h3 p).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h4 hC
  calc _ ≤ β * (C * (24 * HS.vNormSq B)) := mul_le_mul_of_nonneg_left h2 hβ
    _ = _ := by ring

end YMFlow.M456.Proofs.TheoremE
