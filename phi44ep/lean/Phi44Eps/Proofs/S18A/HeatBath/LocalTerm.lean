module

public import Phi44Eps.Proofs.S18A.HeatBath.Schur
public import Phi44Eps.Proofs.S18A.HeatBath.TorusBonds
import Phi44Eps.Proofs.Foundations.HeatBath.Matrix
import Phi44Eps.Proofs.Foundations.HeatBath.Resample
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S18A.HeatBath.Relabel
import Phi44Eps.Proofs.S18A.HeatBath.Weighted
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The kernel `I_t` with the dynamics in a box, and its critical limit

Paper `paper/phi44eps.tex`, lines 9397–9407. `boxDelay` is `𝔼[φ(x)(1 - P_t^Q)φ(y)]` on a torus, where `Q` is a finite set of sites of `ℤ³` that embeds into the torus. "The function
`P_t^Q φ(y)` depends on finitely many spins, and continuously on `b` and on the bonds in `Q`. By Lemma 5.8 the laws of these spins converge in the critical limit."

* `abs_torusDelay_sub_boxDelay_le`: the error of the box, uniformly in the torus.
* `HasLocalLimit`: the parameters and the moments of finitely many spins converge.
* `tendsto_boxDelay`: then `boxDelay` converges. The probability of a configuration in `Q` is a polynomial in the moments.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.IsingResponse

open HeatBath

/-- The bonds of the torus between the sites of a finite set in `ℤ³`. -/
@[expose] noncomputable def torusBondsOn (N : ℕ) [NeZero N] (ε lam : ℝ) (Λ : Finset Site) : Matrix Λ Λ ℝ := fun u v => torusMatrix N ε lam 0 (torusProj N u) (torusProj N v)

/-- `φ(x)(1 - P_t)φ(y)` for the dynamics in `Λ`, at a configuration in `Λ`. -/
@[expose] noncomputable def localTerm {Λ : Finset Site} (b : ℝ) (J : Matrix Λ Λ ℝ) (t : ℝ) (x y : Λ) (τ : Λ → Bool) : ℝ :=
  spinField b τ x * (spinField b τ y - isingMean b J 0 t (fun ψ => ψ y) τ)

/-- `𝔼[φ(x)(1 - P_t^Λ)φ(y)]` on the torus. -/
@[expose] noncomputable def boxDelay (N : ℕ) [NeZero N] (ε lam t : ℝ) {Λ : Finset Site} (x y : Λ) : ℝ :=
  ∑ σ : TorusSite N → Bool, gibbs (-lam) (torusMatrix N ε lam 0) 0 σ * localTerm (-lam) (torusBondsOn N ε lam Λ) t x y fun u => σ (torusProj N u)

/-! ### The error of the box -/

section Error

variable {N : ℕ} [NeZero N] {ε lam : ℝ}

/-- The error of the box `[-n,n]³` for the dynamics on a torus of side `N > 2n`. -/
theorem abs_torusDelay_sub_boxDelay_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hN : 2 * n + 1 ≤ N) (x y : box n)
    (hy : siteNorm y < n) :
    |torusDelay N ε lam t (torusProj N x) (torusProj N y) - boxDelay N ε lam t x y| ≤
      2 * -lam * (-lam * (bondWeight ε * (t * Real.exp (t * -lam * bondWeight ε)))) / (n - siteNorm y) := by
  classical
  have hb : 0 < -lam := neg_pos.2 hlam
  have hcube (u : Site) (hu : u ∈ box n) : InTorusCube N u := FiniteSet.inTorusCube_of_mem_box hN hu
  let Q : Finset (TorusSite N) := (box n).image (torusProj N)
  have hinj : Function.Injective fun u : box n => (⟨torusProj N u, Finset.mem_image_of_mem _ u.2⟩ : Q) := fun u v huv => by
    have h : torusProj N u = torusProj N v := congrArg Subtype.val huv
    exact Subtype.ext (by rw [← hcube u u.2, ← hcube v v.2, h])
  let e : box n ≃ Q := Equiv.ofBijective _ ⟨hinj, fun z => by
    obtain ⟨u, hu, hz⟩ := Finset.mem_image.1 z.2
    exact ⟨⟨u, hu⟩, Subtype.ext hz⟩⟩
  have he (u : box n) : ((e u : Q) : TorusSite N) = torusProj N u := rfl
  have hout (z : TorusSite N) (hz : z ∉ Q) : (n : ℝ) - siteNorm y ≤ torusWeight N (e y : Q) z := by
    refine le_torusWeight (y : Site) fun hc => hz ?_
    exact Finset.mem_image.2 ⟨torusRep z, hc, torusProj_torusRep z⟩
  have hE (σ : TorusSite N → Bool) := box_error_le isPairWeight_torus hb (Correlation.isFerromagnetic_torusMatrix hε lam) (weighted_bond_le hε lam) (bondWeight_nonneg ε) 0 ht Q
    (e y) (sub_pos.2 hy) hout σ
  have hR (σ : TorusSite N → Bool) : isingMean (-lam) ((torusMatrix N ε lam 0).submatrix ((↑) : Q → TorusSite N) (↑)) (fun u : Q => (0 : TorusField N) u) t
      (fun ψ => ψ (e y)) (fun u => σ u) = isingMean (-lam) (torusBondsOn N ε lam (box n)) 0 t (fun ψ => ψ y) fun u => σ (torusProj N u) :=
    (isingMean_relabel e (-lam) ((torusMatrix N ε lam 0).submatrix ((↑) : Q → TorusSite N) (↑)) 0 t y fun u => σ u).symm
  set B := 2 * √(-lam) * (-lam * (bondWeight ε * (t * Real.exp (t * -lam * bondWeight ε)))) / (n - siteNorm y)
  have hterm (σ : TorusSite N → Bool) : |spinField (-lam) σ (torusProj N x) * (spinField (-lam) σ (torusProj N y) -
      isingMean (-lam) (torusMatrix N ε lam 0) 0 t (fun ψ => ψ (torusProj N y)) σ) - localTerm (-lam) (torusBondsOn N ε lam (box n)) t x y fun u => σ (torusProj N u)| ≤
      √(-lam) * B := by
    have h1 := hE σ
    rw [hR, he] at h1
    have h2 : spinField (-lam) σ (torusProj N x) * (spinField (-lam) σ (torusProj N y) - isingMean (-lam) (torusMatrix N ε lam 0) 0 t (fun ψ => ψ (torusProj N y)) σ) -
        localTerm (-lam) (torusBondsOn N ε lam (box n)) t x y (fun u => σ (torusProj N u)) =
        -(spinField (-lam) σ (torusProj N x) * (isingMean (-lam) (torusMatrix N ε lam 0) 0 t (fun ψ => ψ (torusProj N y)) σ -
          isingMean (-lam) (torusBondsOn N ε lam (box n)) 0 t (fun ψ => ψ y) fun u => σ (torusProj N u))) := by
      simp only [localTerm, spinField]
      ring
    rw [h2, abs_neg, abs_mul, spinField_apply, abs_spinValue]
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  rw [torusDelay, delay, boxDelay, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ, |gibbs (-lam) (torusMatrix N ε lam 0) 0 σ * _| ≤ ∑ σ, gibbs (-lam) (torusMatrix N ε lam 0) 0 σ * (√(-lam) * B) := Finset.sum_le_sum fun σ _ => by
        rw [abs_mul, abs_of_pos (gibbs_pos _ _ _ σ)]
        exact mul_le_mul_of_nonneg_left (hterm σ) (gibbs_pos _ _ _ σ).le
    _ = √(-lam) * B := by rw [← Finset.sum_mul, sum_gibbs, one_mul]
    _ = _ := by
        simp only [B]
        rw [← mul_div_assoc]
        congr 1
        linear_combination 2 * (-lam * (bondWeight ε * (t * Real.exp (t * -lam * bondWeight ε)))) * Real.mul_self_sqrt hb.le

end Error

/-! ### The limit -/

/-- Along `l` the masses converge to `lam < 0`, the sides tend to infinity, and the moments of finitely many spins on the tori converge. -/
structure HasLocalLimit (l : Filter (ℝ × ℕ+)) (ε lam : ℝ) (m : Finset Site → ℝ) : Prop where
  range : ε ∈ Set.Icc (0 : ℝ) (1 / 5)
  neg : lam < 0
  mass : Tendsto Prod.fst l (𝓝 lam)
  side : Tendsto (fun q : ℝ × ℕ+ => (q.2 : ℕ)) l atTop
  moments : ∀ S : Finset Site, Tendsto (fun q : ℝ × ℕ+ => ∫ φ, ∏ u ∈ S, φ (torusProj q.2 u) ∂torusLaw q.2 ε ⊤ q.1 0 0) l (𝓝 (m S))

section Limit

/-- `± 1/(2√b)`. -/
private noncomputable def signCoeff (b : ℝ) (s : Bool) : ℝ := (if s then 1 else -1) / (2 * √b)

private theorem factor_eq {b : ℝ} (hb : 0 < b) (s s' : Bool) : signCoeff b s * spinValue b s' + 1 / 2 = if s' = s then 1 else 0 := by
  have h := Real.sqrt_pos.2 hb
  cases s <;> cases s' <;> simp only [signCoeff, spinValue, ite_true, Bool.false_eq_true, reduceCtorEq, ite_false] <;> field_simp <;> norm_num

variable {X : Type} [Fintype X] [DecidableEq X] {Λ : Finset Site}

/-- The mean of a function of the spins at `p(u)`, `u ∈ Λ`, in terms of the moments. -/
private theorem sum_gibbs_local {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (h : X → ℝ) (p : Site → X) (g : (Λ → Bool) → ℝ) :
    ∑ σ, gibbs b J h σ * g (fun u => σ (p u)) = ∑ τ : Λ → Bool, g τ * ∑ S : Finset Λ, ((∏ u ∈ S, signCoeff b (τ u)) * ∏ _u ∈ Finset.univ \ S, (1 / 2 : ℝ)) *
      ∫ φ, ∏ u ∈ S.map (Function.Embedding.subtype _), φ (p u) ∂ferroLaw ⊤ b J h := by
  have h1 (σ : X → Bool) (τ : Λ → Bool) : ∑ S : Finset Λ, ((∏ u ∈ S, signCoeff b (τ u)) * ∏ _u ∈ Finset.univ \ S, (1 / 2 : ℝ)) *
      ∏ u ∈ S.map (Function.Embedding.subtype _), spinField b σ (p u) = if (fun u : Λ => σ (p u)) = τ then 1 else 0 := by
    have h2 := Finset.prod_add (fun u : Λ => signCoeff b (τ u) * spinValue b (σ (p u))) (fun _ => (1 / 2 : ℝ)) Finset.univ
    simp only [factor_eq hb, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_implies, Finset.powerset_univ] at h2
    rw [if_congr funext_iff rfl rfl, h2]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_map, Finset.prod_mul_distrib]
    simp only [Function.Embedding.subtype_apply, spinField_apply]
    ring
  have h3 (σ : X → Bool) : g (fun u => σ (p u)) = ∑ τ : Λ → Bool, g τ * if (fun u : Λ => σ (p u)) = τ then 1 else 0 := by simp
  simp only [integral_law, Finset.mul_sum]
  simp only [h3, ← h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => by ring

/-- **The kernel with the dynamics in a box converges** (line 9406). -/
theorem tendsto_boxDelay {l : Filter (ℝ × ℕ+)} {ε lam : ℝ} {m : Finset Site → ℝ} (H : HasLocalLimit l ε lam m) (t : ℝ) (x y : Λ) :
    ∃ I : ℝ, Tendsto (fun q : ℝ × ℕ+ => boxDelay q.2 ε q.1 t x y) l (𝓝 I) := by
  have hb : Tendsto (fun q : ℝ × ℕ+ => -q.1) l (𝓝 (-lam)) := H.mass.neg
  have hpos : 0 < -lam := neg_pos.2 H.neg
  have hsq : Tendsto (fun q : ℝ × ℕ+ => √(-q.1)) l (𝓝 √(-lam)) := hb.sqrt
  -- the bonds
  let J : Matrix Λ Λ ℝ := fun u v => -(kineticKernel ε (u - v) + if u = v then lam else 0)
  have hJ : Tendsto (fun q : ℝ × ℕ+ => torusBondsOn q.2 ε q.1 Λ) l (𝓝 J) := by
    refine tendsto_pi_nhds.2 fun u => tendsto_pi_nhds.2 fun v => ?_
    have h1 := tendsto_torusKineticKernel H.range (Ns := fun q : ℝ × ℕ+ => (q.2 : ℕ)) H.side ((u : Site) - v)
    have h2 : Tendsto (fun q : ℝ × ℕ+ => if u = v then q.1 else 0) l (𝓝 (if u = v then lam else 0)) := by
      split_ifs
      · exact H.mass
      · exact tendsto_const_nhds
    obtain ⟨n, hn⟩ := FiniteSet.exists_subset_box Λ
    refine (h1.add h2).neg.congr' ?_
    filter_upwards [H.side.eventually_ge_atTop (2 * n + 1)] with q hq
    have hc (w : Λ) : InTorusCube (q.2 : ℕ) w := FiniteSet.inTorusCube_of_mem_box hq (hn w.2)
    have he : torusProj (q.2 : ℕ) u = torusProj (q.2 : ℕ) v ↔ u = v := ⟨fun h => Subtype.ext (by rw [← hc u, ← hc v, h]), fun h => by rw [h]⟩
    simp only [torusBondsOn, torusMatrix, FiniteSet.torusProj_sub, he, Pi.zero_apply, add_zero]
  -- the dynamics in the box
  have hspin (τ : Λ → Bool) (u : Λ) : Tendsto (fun q : ℝ × ℕ+ => spinField (-q.1) τ u) l (𝓝 (spinField (-lam) τ u)) := by
    unfold spinField
    split_ifs
    · exact hsq
    · exact hsq.neg
  have hmean (τ : Λ → Bool) : Tendsto (fun q : ℝ × ℕ+ => isingMean (-q.1) (torusBondsOn q.2 ε q.1 Λ) 0 t (fun ψ => ψ y) τ) l (𝓝 (isingMean (-lam) J 0 t (fun ψ => ψ y) τ)) := by
    refine tendsto_finsetSum _ fun ρ _ => Tendsto.mul ?_ (hspin ρ y)
    exact (((isingHeatBathMatrix Λ).1 τ ρ).tendsto (-lam, J, 0, t)).comp (hb.prodMk_nhds (hJ.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)))
  have hloc (τ : Λ → Bool) : Tendsto (fun q : ℝ × ℕ+ => localTerm (-q.1) (torusBondsOn q.2 ε q.1 Λ) t x y τ) l (𝓝 (localTerm (-lam) J t x y τ)) :=
    (hspin τ x).mul ((hspin τ y).sub (hmean τ))
  have hsign (s : Bool) : Tendsto (fun q : ℝ × ℕ+ => signCoeff (-q.1) s) l (𝓝 (signCoeff (-lam) s)) :=
    tendsto_const_nhds.div (hsq.const_mul 2) (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hpos).ne')
  refine ⟨_, Tendsto.congr' ?_ (tendsto_finsetSum Finset.univ fun τ _ => (hloc τ).mul (tendsto_finsetSum Finset.univ fun S _ =>
    ((tendsto_finsetProd S fun u _ => hsign (τ u)).mul (tendsto_const_nhds (x := ∏ _u ∈ Finset.univ \ S, (1 / 2 : ℝ)))).mul (H.moments (S.map (Function.Embedding.subtype _)))))⟩
  filter_upwards [H.mass.eventually_lt_const H.neg] with q hq
  exact (sum_gibbs_local (neg_pos.2 hq) (torusMatrix q.2 ε q.1 0) 0 (torusProj q.2) (localTerm (-q.1) (torusBondsOn q.2 ε q.1 Λ) t x y)).symm

end Limit

end Phi44Eps.Proofs.IsingResponse
