module

public import SigmaModel.Statements.Gap.Trials

/-!
# l.gap.overlap in parts, P2:L6059–6098
A trial starts from a prescribed frontier. The sites ahead of it form one rectangle: past one
end of the overlap for an interval, past both overlaps on a circle. After the trial every site
behind the new frontier is revealed. The mismatch then does not matter, since the next trial
allows any two assignments behind it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- The free sites after the collars have advanced by t columns, starting from the first end
(fwd = true) or from the second end of the split. On a circle both overlaps are used. -/
def Gap.Rectangle.ahead {w : ℕ} (D : Rectangle w) (axis fwd : Bool) (k b t : ℕ) : Rectangle w :=
  let N := D.axisLength axis
  if N = w then
    if fwd then D.slice axis (k+N/2+t) (N-N/2+b-2*t) else D.slice axis (k+t) (N/2+b-2*t)
  else if fwd then D.slice axis (k+t) (N-k-t) else D.slice axis 0 (k+b-t)

/-- The end which is prescribed at the start, and the end which remains. -/
def Gap.Rectangle.endAt {w : ℕ} (D : Rectangle w) (axis fwd : Bool) (k b : ℕ) :
    Finset (Site w w) :=
  if fwd then (D.ends axis k b).1 else (D.ends axis k b).2

/-- Set identities at the start and at the end of the overlap. -/
def GapAheadEnds.Stmt : Prop :=
  ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ (D : Rectangle w) (axis fwd : Bool) (k b : ℕ),
    D.legalSplit axis k b →
      Finset.univ \ (D.ahead axis fwd k b 0).sites =
        (Finset.univ \ D.sites) ∪ D.endAt axis fwd k b ∧
      (D.ahead axis fwd k b b).sites = D.endAt axis (!fwd) k b

/-- One trial of width at most 4B, P2:L6072–6095: a set behind the new frontier is matched with
probability at least N^(-1/8), and then the laws on the other end are within N^(-11). -/
def GapOverlapTrial.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ j, let v := F j
    ∀ (D : Rectangle v.w) (axis fwd : Bool) (k b t : ℕ), N₀ ≤ D.longest →
      D.legalSplit axis k b → D.longest ≤ b*b → (b-1)*(b-1) < D.longest →
      let B := ⌈(D.longest:ℝ)^(1/4:ℝ)⌉₊
      t+4*B ≤ b →
      let S := fun t => Finset.univ \ (D.ahead axis fwd k b t).sites
      Finset.univ \ D.sites ⊆ S t ∧
      ∀ q q' : v.Array, (∀ x ∈ Finset.univ \ D.sites, q x = q' x) →
        ∃ (t' : ℕ) (T : v.Sites), t' ≤ t+4*B ∧ S t ⊆ S t' ∧ T ⊆ S t' ∧
          Bg.tv (marginal (v.given (S t) q) T) (marginal (v.given (S t) q') T) ≤
            ENNReal.ofReal (1-(D.longest:ℝ)^(-(1/8):ℝ)) ∧
          ∀ z z' : v.Array, (∀ x ∈ S t, z x = q x) → (∀ x ∈ S t, z' x = q' x) →
            (∀ x ∈ T, z x = z' x) →
            Bg.tv (marginal (v.given (S t') z) (D.endAt axis (!fwd) k b))
              (marginal (v.given (S t') z') (D.endAt axis (!fwd) k b)) ≤
                ENNReal.ofReal ((D.longest:ℝ)^(-11:ℝ))

/-- The scalar estimate of all trials together, P2:L6095–6097. -/
theorem gapTrialScalar : ∃ C : ℝ, 0 < C ∧ ∀ N b : ℕ, 40^4 ≤ N → N ≤ b*b →
    (1-(N:ℝ)^(-(1/8):ℝ))^(b/(4*⌈(N:ℝ)^(1/4:ℝ)⌉₊)) ≤ C*(N:ℝ)^(-10:ℝ) := by
  refine ⟨(Nat.factorial 80:ℝ)*10^80,by positivity,fun N b hN hb => ?_⟩
  have hNr : (40:ℝ)^4 ≤ N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hNr
  have hN0 : (0:ℝ) < N := by linarith
  set a := (N:ℝ)^(1/4:ℝ) with ha
  set y := (N:ℝ)^(1/8:ℝ) with hy
  have hy0 : 0 < y := by positivity
  have hay : a = y*y := by
    rw [ha,hy,← Real.rpow_add hN0]; norm_num
  have ha40 : 40 ≤ a := by
    have h := Real.rpow_le_rpow (by positivity) hNr (show (0:ℝ) ≤ 1/4 by norm_num)
    rwa [show ((40:ℝ)^4)^(1/4:ℝ) = 40 by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num] at h
  have hba : a*a ≤ b := by
    have h1 : a*a = Real.sqrt N := by
      rw [ha,← Real.rpow_add hN0,Real.sqrt_eq_rpow]; norm_num
    rw [h1]
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩
    have : (N:ℝ) ≤ b*b := by exact_mod_cast hb
    nlinarith
  set B := ⌈a⌉₊ with hB
  have hB1 : (B:ℝ) < a+1 := Nat.ceil_lt_add_one (by positivity)
  have hB0 : 0 < 4*B := by
    have : 0 < B := Nat.ceil_pos.mpr (by positivity)
    omega
  have hm : a/10 ≤ ((b/(4*B):ℕ):ℝ) := by
    have h1 : (b:ℝ) < ((b/(4*B):ℕ)+1)*(4*B) := by
      have h2 : b < (b/(4*B)+1)*(4*B) := by
        have h3 := Nat.div_add_mod b (4*B)
        have h4 := Nat.mod_lt b hB0
        nlinarith
      exact_mod_cast h2
    by_contra h
    push Not at h
    have h2 : (((b/(4*B):ℕ):ℝ)+1)*(4*B) ≤ (a/10+1)*(4*(a+1)) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith
  have hp1 : (N:ℝ)^(-(1/8):ℝ) = y⁻¹ := by rw [hy,← Real.rpow_neg hN0.le]
  have hy1 : 1 ≤ y := by
    rw [hy]; exact Real.one_le_rpow hN1 (by norm_num)
  have hinv : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1
  have h1 : (1-y⁻¹)^(b/(4*B)) ≤ Real.exp (-(y/10)) := by
    have h2 : 1-y⁻¹ ≤ Real.exp (-y⁻¹) := by
      have := Real.add_one_le_exp (-y⁻¹); linarith
    refine (pow_le_pow_left₀ (by linarith) h2 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h3 : y/10 ≤ ((b/(4*B):ℕ):ℝ)*y⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ hy0]
      calc y/10*y = a/10 := by rw [hay]; ring
        _ ≤ _ := hm
    linarith
  rw [hp1]
  refine h1.trans ?_
  have h4 : (y/10)^80/(Nat.factorial 80) ≤ Real.exp (y/10) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 80
  have h5 : y^80 = (N:ℝ)^(10:ℕ) := by
    rw [hy,← Real.rpow_natCast,← Real.rpow_mul hN0.le,← Real.rpow_natCast]; norm_num
  rw [show (-10:ℝ) = -((10:ℕ):ℝ) by norm_num,Real.rpow_neg hN0.le,Real.rpow_natCast,Real.exp_neg,
    ← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (Real.exp_pos _),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),one_mul,← h5]
  have hf : (0:ℝ) < Nat.factorial 80 := by positivity
  rw [div_le_iff₀ hf] at h4
  calc y^80 = (y/10)^80*10^80 := by rw [div_pow]; field_simp
    _ ≤ (Real.exp (y/10)*(Nat.factorial 80))*10^80 := by gcongr
    _ = _ := by ring

/-- l.gap.overlap from the trial, P2:L6095–6098. -/
theorem assembleGapOverlap (trial : GapOverlapTrial.Stmt) (recur : GapTrialRecursion.Stmt)
    (ends : GapAheadEnds.Stmt) : GapOverlap.Stmt := by
  intro X _ _ F hF hsel
  obtain ⟨N₀,hN₀,trial⟩ := trial X F hF hsel
  obtain ⟨Ci,ci,hCi,hci,hreg⟩ := hF
  obtain ⟨C₁,hC₁,scalar⟩ := gapTrialScalar
  let N₁ := max N₀ (40^4)
  have hN₁ : (1:ℝ) ≤ N₁ := by exact_mod_cast hN₀.trans (le_max_left _ _)
  refine ⟨(N₁:ℝ)^(10:ℝ)+C₁+1,by positivity,?_⟩
  intro j v D axis k b hleg hb1 hb2 q q'
  have main : ∀ fwd : Bool, (∀ x ∈ Finset.univ \ D.sites, q x = q' x) →
      Bg.tv (marginal (v.given (Finset.univ \ D.sites ∪ D.endAt axis fwd k b) q)
          (D.endAt axis (!fwd) k b))
        (marginal (v.given (Finset.univ \ D.sites ∪ D.endAt axis fwd k b) q')
          (D.endAt axis (!fwd) k b)) ≤
        ENNReal.ofReal (((N₁:ℝ)^(10:ℝ)+C₁+1)*(D.longest:ℝ)^(-10:ℝ)) := by
    intro fwd hq
    have hL : 1 ≤ D.longest := by
      have := hleg.1.1.1; exact le_trans this (le_max_left _ _)
    have hLr : (1:ℝ) ≤ D.longest := by exact_mod_cast hL
    have hL0 : (0:ℝ) < D.longest := by linarith
    let S := fun t => Finset.univ \ (D.ahead axis fwd k b t).sites
    let B := ⌈(D.longest:ℝ)^(1/4:ℝ)⌉₊
    obtain ⟨e1,e2⟩ := ends v.w (hreg j).1 D axis fwd k b hleg
    let m := if N₁ ≤ D.longest then b/(4*B) else 0
    let p := (D.longest:ℝ)^(-(1/8):ℝ)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLr (by norm_num)
    have h := recur X v Ci ci hCi hci (hreg j).2.1 m
      (fun i S' => ∃ t, t ≤ i*(4*B) ∧ S' = S t) (Finset.univ \ D.sites)
      (D.endAt axis (!fwd) k b) p ((D.longest:ℝ)^(-11:ℝ)) hp0 hp1 (by positivity)
      (by
        intro i hi S' hS'
        obtain ⟨t,ht,rfl⟩ := hS'
        have hN : N₁ ≤ D.longest := by
          by_contra h; simp only [m,h,ite_false] at hi; omega
        have hm : i+1 ≤ b/(4*B) := by simp only [m,hN,ite_true] at hi; exact hi
        have hb : t+4*B ≤ b := by
          have h1 : (i+1)*(4*B) ≤ b := (Nat.mul_le_mul_right _ hm).trans (Nat.div_mul_le_self _ _)
          nlinarith
        obtain ⟨g1,g2⟩ := trial j D axis fwd k b t ((le_max_left _ _).trans hN) hleg hb1 hb2 hb
        refine ⟨g1,fun q q' hqq => ?_⟩
        obtain ⟨t',T,a1,a2,a3,a4,a5⟩ := g2 q q' hqq
        exact ⟨S t',T,⟨t',by change t' ≤ t+4*B at a1; nlinarith,rfl⟩,a2,a3,a4,a5⟩)
      (S 0) ⟨0,Nat.zero_le _,rfl⟩ q q' hq
    simp only [S] at h
    rw [e1] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h11 : (D.longest:ℝ)^(-11:ℝ) ≤ (D.longest:ℝ)^(-10:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hLr (by norm_num)
    have hpos : 0 < (D.longest:ℝ)^(-10:ℝ) := by positivity
    by_cases hN : N₁ ≤ D.longest
    · simp only [m,hN,ite_true]
      have h1 := scalar D.longest b ((le_max_right _ _).trans hN) hb1
      have h2 : 0 ≤ (N₁:ℝ)^(10:ℝ)*(D.longest:ℝ)^(-10:ℝ) := by positivity
      calc _ ≤ C₁*(D.longest:ℝ)^(-10:ℝ)+(D.longest:ℝ)^(-10:ℝ) := add_le_add h1 h11
        _ ≤ _ := by nlinarith
    · simp only [m,hN,ite_false,pow_zero]
      have hN' : (D.longest:ℝ) ≤ N₁ := by exact_mod_cast (not_le.mp hN).le
      have h1 : 1 ≤ (N₁:ℝ)^(10:ℝ)*(D.longest:ℝ)^(-10:ℝ) := by
        rw [Real.rpow_neg hL0.le,← div_eq_mul_inv,one_le_div (by positivity)]
        exact Real.rpow_le_rpow hL0.le hN' (by norm_num)
      have h2 : 0 ≤ C₁*(D.longest:ℝ)^(-10:ℝ) := by positivity
      nlinarith
  exact ⟨main true,main false⟩

end SigmaModel
