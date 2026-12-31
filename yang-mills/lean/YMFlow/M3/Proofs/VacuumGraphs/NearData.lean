module

public import YMFlow.M3.Proofs.VacuumGraphs.GaussLink
public import YMFlow.M3.Proofs.VacuumGraphs.Vert
public import YMFlow.M3.Proofs.VacuumGraphs.GraphT

/-!
# The Laplace data near the critical point and the graph sum

In the free coordinates `y ↦ Π_𝔨 j y` the exponent is `f_N = Φ(exp(Π_𝔨 j y)U, V) - Φ(U, V)`, the amplitude
`u_E = W₁ - log 𝔥 - log|det|` and `w_E = W₂`. Their Taylor coefficients are the vertex polynomials of `vertexT`
at `L y`, `L = Π_𝔨 j` (`tcoef_vf`); the line `Π_𝔨 𝒢^𝒯 Π_𝔨*` is `L 𝒞 Lᵀ` (`lineT_eq`), so `coefLap` is the graph
sum `graphSumT … 2` (`coefLap_eq_graphSumT`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (jMat)
open YMFlow.Lib.Laplace (lMat projMat)

open YMFlow Finset Matrix YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {TT : Type} (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj)
  (H : HaarChart N) {Lc Lf : ℕ+} (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N))
  (tg : GaugeTarget (Torus Lf) N TT) (G : GaugeKernels (Torus Lf) N TT)

/-- The vertex values as a family on the field labels. -/
def vxT : VKind → (d : ℕ) → (Fin d → FLabT Lf N) → ℝ := fun κ d is =>
  vertexT K W0 W1 W2 H V U tg G κ (d := d) is

/-- The exponent `f_N` in the free coordinates. -/
def fN (x : EuclideanSpace ℝ (FreeLinkT K.b Lf N)) : ℝ :=
  vertexFnT K W0 W1 W2 H V U tg G .phi (lE K.b tg G U x) - vertexFnT K W0 W1 W2 H V U tg G .phi 0

/-- The amplitude `u_E` in the free coordinates. -/
def uE (x : EuclideanSpace ℝ (FreeLinkT K.b Lf N)) : ℝ :=
  vertexFnT K W0 W1 W2 H V U tg G .w1 (lE K.b tg G U x) + vertexFnT K W0 W1 W2 H V U tg G .logh (lE K.b tg G U x) +
    vertexFnT K W0 W1 W2 H V U tg G .logdet (lE K.b tg G U x)

/-- The correction `w_E` in the free coordinates. -/
def wE (x : EuclideanSpace ℝ (FreeLinkT K.b Lf N)) : ℝ :=
  vertexFnT K W0 W1 W2 H V U tg G .w2 (lE K.b tg G U x)

theorem contDiffAt_vf_lE {κ : VKind} {n : WithTop ℕ∞}
    (hF : ContDiffAt ℝ n (vertexFnT K W0 W1 W2 H V U tg G κ) 0) :
    ContDiffAt ℝ n (vertexFnT K W0 W1 W2 H V U tg G κ ∘ lE K.b tg G U) 0 := by
  have hF' : ContDiffAt ℝ n (vertexFnT K W0 W1 W2 H V U tg G κ) (lE K.b tg G U 0) := by
    rw [map_zero]; exact hF
  exact hF'.comp 0 (lE K.b tg G U).contDiff.contDiffAt

/-- **The Taylor coefficients of a vertex function are the vertex polynomials.** -/
theorem tcoef_vf (κ : VKind) {d : ℕ} (hF : ContDiffAt ℝ d (vertexFnT K W0 W1 W2 H V U tg G κ) 0)
    (y : EuclideanSpace ℝ (FreeLinkT K.b Lf N)) :
    tcoef (vertexFnT K W0 W1 W2 H V U tg G κ ∘ lE K.b tg G U) d y =
      vpoly (vxT K W0 W1 W2 H V U tg G) κ d (YMFlow.Lib.Gaussian.matCLM (lMat K.b tg G U) y) / d.factorial := by
  rw [tcoef_comp_lE tg G U _ hF y, div_eq_inv_mul]
  congr 1

/-- **The line is `L 𝒞 Lᵀ`.** -/
theorem lineT_eq (i j : FLabT Lf N) :
    lineT K W0 V U tg G i j = (lMat K.b tg G U * CfieldT K W0 V U * (lMat K.b tg G U)ᵀ) i j := by
  have hT : ∀ k l, treeInvT K W0 V U k l =
      (jMat K.b Lf N * CfieldT K W0 V U * (jMat K.b Lf N)ᵀ) k l := fun k l => by
    simp only [treeInvT, mul_apply, transpose_apply, jMat]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h.2⟩]
      · rw [Finset.sum_eq_single ⟨k, h.1⟩]
        · simp
        · intro f _ hf
          have : k ≠ f.1 := fun e => hf (Subtype.ext e.symm)
          simp [this]
        · simp
      · intro f _ hf
        have : l ≠ f.1 := fun e => hf (Subtype.ext e.symm)
        simp [this]
      · simp
    · symm
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hl : l = f.1
      · by_cases hk : ∃ g : FreeLinkT K.b Lf N, k = g.1
        · obtain ⟨g, rfl⟩ := hk
          exact absurd ⟨g.2, hl ▸ f.2⟩ h
        · push Not at hk
          simp only [hl, if_true, mul_one]
          refine Finset.sum_eq_zero fun g _ => ?_
          simp [hk g]
      · simp [hl]
  have e1 : lineT K W0 V U tg G i j = (projMat K.b tg G U *
      (jMat K.b Lf N * CfieldT K W0 V U * (jMat K.b Lf N)ᵀ) * (projMat K.b tg G U)ᵀ) i j := by
    simp only [lineT, hT, mul_apply, transpose_apply, projMat, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e1, lMat, transpose_mul]
  simp only [Matrix.mul_assoc]

variable {K W0 W1 W2 H V U tg G}

/-- **`coefLap` of the free-coordinate data is the graph sum at `h = 2`.** -/
theorem coefLap_eq_graphSumT
    (hs : ∀ κ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vertexFnT K W0 W1 W2 H V U tg G κ) 0)
    (hM : (critHessT K W0 V U).PosDef)
    (h2 : ∀ y, tcoef (vertexFnT K W0 W1 W2 H V U tg G .phi ∘ lE K.b tg G U) 2 y =
      1 / 2 * (y.ofLp ⬝ᵥ critHessT K W0 V U *ᵥ y.ofLp)) :
    coefLap (fN K W0 W1 W2 H V U tg G) (uE K W0 W1 W2 H V U tg G) (wE K W0 W1 W2 H V U tg G) =
      graphSumT K W0 W1 W2 H V U tg G 2 le_rfl := by
  have hle : ∀ k : ℕ, ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k =>
    WithTop.coe_le_coe.2 le_top
  have hc : ∀ κ (k : ℕ), ContDiffAt ℝ k (vertexFnT K W0 W1 W2 H V U tg G κ ∘ lE K.b tg G U) 0 := fun κ k =>
    contDiffAt_vf_lE K W0 W1 W2 H V U tg G ((hs κ).of_le (hle k))
  have hv : ∀ κ (k : ℕ) y, tcoef (vertexFnT K W0 W1 W2 H V U tg G κ ∘ lE K.b tg G U) k y =
      vpoly (vxT K W0 W1 W2 H V U tg G) κ k (YMFlow.Lib.Gaussian.matCLM (lMat K.b tg G U) y) / k.factorial :=
    fun κ k y => tcoef_vf K W0 W1 W2 H V U tg G κ ((hs κ).of_le (hle k)) y
  have hfE : ∀ k, k ≠ 0 → ∀ y, tcoef (fN K W0 W1 W2 H V U tg G) k y =
      tcoef (vertexFnT K W0 W1 W2 H V U tg G .phi ∘ lE K.b tg G U) k y := fun k hk y =>
    tcoef_sub_const (vertexFnT K W0 W1 W2 H V U tg G .phi ∘ lE K.b tg G U) _ hk (hc .phi k) y
  have huE : ∀ k y, tcoef (uE K W0 W1 W2 H V U tg G) k y =
      tcoef (vertexFnT K W0 W1 W2 H V U tg G .w1 ∘ lE K.b tg G U) k y +
      tcoef (vertexFnT K W0 W1 W2 H V U tg G .logh ∘ lE K.b tg G U) k y +
      tcoef (vertexFnT K W0 W1 W2 H V U tg G .logdet ∘ lE K.b tg G U) k y := fun k y => by
    have e : uE K W0 W1 W2 H V U tg G = fun x =>
        (fun x => (vertexFnT K W0 W1 W2 H V U tg G .w1 ∘ lE K.b tg G U) x +
          (vertexFnT K W0 W1 W2 H V U tg G .logh ∘ lE K.b tg G U) x) x +
        (vertexFnT K W0 W1 W2 H V U tg G .logdet ∘ lE K.b tg G U) x := rfl
    rw [e, tcoef_add ((hc .w1 k).add (hc .logh k)) (hc .logdet k), tcoef_add (hc .w1 k) (hc .logh k)]
  have hw0 : wE K W0 W1 W2 H V U tg G 0 =
      vpoly (vxT K W0 W1 W2 H V U tg G) .w2 0 (YMFlow.Lib.Gaussian.matCLM (lMat K.b tg G U) 0) / (0 : ℕ).factorial := by
    rw [← hv .w2 0 0, tcoef_zero]
    rfl
  rw [graphSumT_eq_abs, coefLap_eq_absGraphSum (vxT K W0 W1 W2 H V U tg G) hM (lMat K.b tg G U)]
  · congr 1
    funext i j
    rw [lineT_eq]
    rfl
  · intro y
    rw [hfE 2 two_ne_zero, h2]
  · intro y
    rw [hfE 3 (by norm_num), huE, hv, hv, hv, hv]
    simp only [Q1, Fin.sum_univ_four, B1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · intro y
    rw [hfE 4 (by norm_num), huE, hv, hv, hv, hv, hw0]
    simp only [Q2, Fin.sum_univ_five, B2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hz : vpoly (vxT K W0 W1 W2 H V U tg G) .w2 0 (YMFlow.Lib.Gaussian.matCLM (lMat K.b tg G U) 0) =
        vpoly (vxT K W0 W1 W2 H V U tg G) .w2 0 (YMFlow.Lib.Gaussian.matCLM (lMat K.b tg G U) y) := by
      simp [vpoly]
    rw [hz]
    ring

end YMFlow.M3.Proofs.VacuumGraphs
