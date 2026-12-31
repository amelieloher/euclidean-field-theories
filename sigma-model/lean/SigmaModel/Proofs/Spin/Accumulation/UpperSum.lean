module

public import SigmaModel.Proofs.Spin.Accumulation.Upper
public import SigmaModel.Proofs.Spin.Accumulation.ScaleBudget

/-! Summation of the common-ancestor range, L3774–L3783. -/

public section

namespace SigmaModel.SpinAccumulation

noncomputable section

open Real

private theorem upper_budget_arith (K d h f δ η r J : ℝ)
    (hK : 0 ≤ K) (hd : 0 ≤ d) (hh : 0 ≤ h) (hf : 0 ≤ f)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hr : r ≤ η) (hJ : 0 ≤ J) :
    d*(f*(8*K^4*δ+4*K^5*r+K^4*J))+
      f*(K*(δ+η)+3*K^2*r) ≤
      (h+1+d*(8*K^4+4*K^5+K^4)+2*K+3*K^2)*f*(δ+η+J) := by
  let K' := h+1+d*(8*K^4+4*K^5+K^4)+2*K+3*K^2
  have h4 : d*8*K^4+K ≤ K' := by
    dsimp [K']
    nlinarith [mul_nonneg hd (show 0 ≤ 4*K^5+K^4 by positivity)]
  have h5 : d*4*K^5+K+3*K^2 ≤ K' := by
    dsimp [K']
    nlinarith [mul_nonneg hd (show 0 ≤ 8*K^4+K^4 by positivity)]
  have h6 : d*K^4 ≤ K' := by
    dsimp [K']
    nlinarith [mul_nonneg hd (show 0 ≤ 8*K^4+4*K^5 by positivity)]
  have hrec := mul_le_mul_of_nonneg_left hr (show 0 ≤ d*4*K^5+3*K^2 by positivity)
  calc
    _ = f*((d*8*K^4+K)*δ+K*η+(d*4*K^5+3*K^2)*r+d*K^4*J) := by ring
    _ ≤ f*((d*8*K^4+K)*δ+K*η+(d*4*K^5+3*K^2)*η+d*K^4*J) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hrec) le_rfl) hf
    _ = f*((d*8*K^4+K)*δ+(d*4*K^5+K+3*K^2)*η+d*K^4*J) := by ring
    _ ≤ f*(K'*δ+K'*η+K'*J) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right h4 hδ) (mul_le_mul_of_nonneg_right h5 hη))
        (mul_le_mul_of_nonneg_right h6 hJ)) hf
    _ = _ := by dsimp [K']; ring

theorem upper_sum {n : ℕ} (hn : 3 ≤ n) (ρ K h : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hK : 1 ≤ K) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j m : ℕ} {B : ℝ} (_hB : 1 ≤ B) (_hm : m = j+⌈h*log B⌉₊)
    (u : Lattice →₀ ℝ) (_hz : u.sum (fun _ a => a) = 0)
    (X : TorusChain) (p : ∀ i, Lattice → X.Grp i → ℝ)
    (Q : ∀ i, X.Grp i → X.Grp i → ℝ) (w : ℕ → Lattice → ℝ)
    (b t : ℕ → ℝ) (E : ℕ → Lattice → Lattice → ℝ)
    (_hlevel : ∀ i ∈ Finset.Ico j m,
      B/4 ≤ b i ∧ 0 ≤ t i ∧ t i ≤ 1 ∧
      (∀ x ∈ u.support, |w i x| ≤ 2 ∧ |w i x-t i| ≤ K/B) ∧
      |t i^2/b i-1/B| ≤ K*(1+(i-j : ℕ))/B^2 ∧
      (∀ v z, |Q i v z| ≤ K) ∧
      (∀ x ∈ u.support, ∑ v, |p i x v| ≤ K) ∧
      (∀ x ∈ u.support, ∑ v, |p i x v-p i 0 v| ≤ K*ρ^(i-j)) ∧
      (∀ x ∈ u.support, ∀ y ∈ u.support, |E i x y| ≤ K/B^2) ∧
      |spinQuadratic (E i) u| ≤ K*mass u^2/B^2*(ρ^(i-j)+(sqrt B)⁻¹)),
    |∑ i ∈ Finset.Ico j m, spinQuadratic (fun x y =>
        ((n:ℝ)-1)*(w i x*w i y/b i-1/B)*rowBilin (Q i) (p i x) (p i y) +
        w i x*w i y*E i x y) u| ≤ C*mass u^2/B^2 := by
  let d := (n:ℝ)-1
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hKp : 0 < K := by linarith
  let K' := h+1+d*(8*K^4+4*K^5+K^4)+2*K+3*K^2
  have hK' : 0 < K' := by dsimp [K']; positivity
  obtain ⟨C,hC,H⟩ := SpinVarianceAbove.proof ρ K' hρ hρ₁ hK'
  refine ⟨C,hC,?_⟩
  intro j m B hB hm u hz X p Q w b t E Hlevel
  have hBpos : 0 < B := by linarith
  have hBrec : B⁻¹ ≤ (sqrt B)⁻¹ := by
    apply inv_anti₀ (sqrt_pos.mpr hBpos)
    have hs := sq_sqrt hBpos.le
    have hsn := sqrt_nonneg B
    nlinarith [sq_nonneg (sqrt B-1)]
  let err (k : ℕ) := spinQuadratic (fun x y =>
        d*(w (j+k) x*w (j+k) y/b (j+k)-1/B)*rowBilin (Q (j+k)) (p (j+k) x) (p (j+k) y) +
        w (j+k) x*w (j+k) y*E (j+k) x y) u
  have hm' : m-j ≤ ⌈K'*log B⌉₊ := by
    rw [hm,Nat.add_sub_cancel_left]
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_right _ (log_nonneg hB)
    dsimp [K']
    have hp := mul_nonneg hd (show 0 ≤ 8*K^4+4*K^5+K^4 by positivity)
    linarith [sq_nonneg K,hh]
  have hbound (k : ℕ) (hk : k < m-j) :
      |err k| ≤ K'*mass u^2/B^2*(ρ^k+(sqrt B)⁻¹+(1+(k:ℝ))*ρ^(2*k)) := by
    let i := j+k
    have hi : i ∈ Finset.Ico j m := Finset.mem_Ico.mpr ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩
    obtain ⟨hb,ht,ht',hw,hcoef,hQ,hp,hp',hE,hcommon⟩ := Hlevel i hi
    have hidx : i-j = k := by simp [i]
    rw [hidx] at hcoef hp' hcommon
    have hlead := upper_leading u (Q i) (p i) (w i) hB hb hK ht ht'
      (pow_nonneg hρ.le _) (by positivity : 0 ≤ 1+(k:ℝ)) hz hQ hp hp'
      (fun x hx => (hw x hx).2) hcoef
    have herr := upper_error hB hK ht ht' u (w i) (E i)
      (pow_nonneg hρ.le _) (by positivity : 0 ≤ (sqrt B)⁻¹) hw hE hcommon
    have he : err k = d*spinQuadratic (fun x y =>
        (w i x*w i y/b i-1/B)*rowBilin (Q i) (p i x) (p i y)) u +
      spinQuadratic (fun x y => w i x*w i y*E i x y) u := by
      rw [← quadratic_scale,← quadratic_add]
      exact quadratic_congr u (fun _ _ _ _ => by dsimp [err,i]; ring)
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hd]
    have h1 := mul_le_mul_of_nonneg_left hlead hd
    have h2 := add_le_add h1 herr
    refine h2.trans ?_
    rw [show ρ^(2*k) = (ρ^k)^2 by rw [mul_comm,pow_mul]]
    have hrec : 1/B ≤ (sqrt B)⁻¹ := by simpa only [one_div] using hBrec
    have h3 := upper_budget_arith K d h (mass u^2/B^2) (ρ^k) ((sqrt B)⁻¹)
      (1/B) ((1+(k:ℝ))*(ρ^k)^2) hKp.le hd hh.le (by positivity) (by positivity)
      (by positivity) hrec (by positivity)
    convert h3 using 1 <;> (try dsimp [K']) <;> ring

  rw [Finset.sum_Ico_eq_sum_range]
  exact H B (mass u) hB (mass_nonneg u) (m-j) hm' err hbound

end

end SigmaModel.SpinAccumulation


