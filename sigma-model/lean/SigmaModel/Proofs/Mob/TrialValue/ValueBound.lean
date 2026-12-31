module

public import SigmaModel.Proofs.Mob.TrialValue.CellMoment
public import SigmaModel.Proofs.Mob.TrialValue.Conditional
public import SigmaModel.Proofs.Mob.TrialValue.Scales

/-! The full box value estimate of MobTrialValue, L5521–L5531. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialValueTools

private theorem profileMean_sum {R s : ℕ} (hs : 0 < s) (a : Site R R) (c : Site R R → ℂ) :
    (s : ℂ)^2 * mobProfileMean c a s = ∑ x : MobOffset s, c (mobSite a x) := by
  unfold mobProfileMean mobAverage
  simp only [one_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  have he : (fun x : MobOffset s => c (mobSite a x)) =
      (fun x => c (a + ((x.1.val : ZMod R), (x.2.val : ZMod R)))) := rfl
  rw [he, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (pow_ne_zero 2 hs.ne')),
    one_mul]

/-- Rewrite the conditional value test as a full-law sum over the lifted fine cells. -/
theorem trial_error_eq {R n L J k : ℕ} [NeZero L] [NeZero R]
    (hk : k ≤ J) (hR : L^J ≤ R) (a : Site R R) (ρ : ℝ → ℝ) (c₀ : ℝ)
    (B : ℕ → ℝ) (S : ℝ) (c : Site R R → ℂ) (q : Config (Site R R) n) :
    let Q := square a (L^J)
    let Y := fun a' q => mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a' q))
    mobTrialWave Q c (Q.restrict q) -
      mobTrialDirection (L := L) ρ c₀ B k (L^(J-k)) S a Q c (ambient (Q.restrict q)) =
      (∑ x : MobOffset (L^J), c (mobSite a x) *
        (firstCoord (q (mobSite a x) : Amb n) : ℂ)) -
      (S : ℂ) * fineValue (s := L^k) (d := L^(J-k)) a c Y q := by
  dsimp only
  have hpow : L^k * L^(J-k) = L^J := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hread (x : MobOffset (L^(J-k))) (z : MobOffset (L^k)) :
      mobSite (corner a (L^k) x) z ∈ square a (L^J) := by
    rw [← hpow]
    apply child_subset a x
    rw [MobNested.square_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ z)
  have hX : mobTrialWave (square a (L^J)) c ((square a (L^J)).restrict q) =
      ∑ x : MobOffset (L^J), c (mobSite a x) *
        (firstCoord (q (mobSite a x) : Amb n) : ℂ) := by
    unfold mobTrialWave
    rw [← MobNested.square_sum a (Or.inr hR) (Or.inr hR)
      (fun x => c x * (firstCoord (q x : Amb n) : ℂ))]
    exact Finset.sum_attach (square a (L^J)) (fun x =>
      c x * (firstCoord (q x : Amb n) : ℂ))
  rw [hX]
  congr 1
  unfold mobTrialDirection fineValue
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have hy : mobDirection (L := L) ρ c₀ B k
      (fun z => if h : mobSite (corner a (L^k) x) z ∈ square a (L^J) then
        ambient ((square a (L^J)).restrict q) ⟨_, h⟩ else 0) =
      mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins (corner a (L^k) x) q)) := by
    congr 1
    funext z
    simp [hread, ambient, mobCellSpins]
  change ((L^k : ℕ) : ℂ)^2 * mobProfileMean c (corner a (L^k) x) (L^k) *
      (firstCoord (mobDirection (L := L) ρ c₀ B k (fun z =>
        if h : mobSite (corner a (L^k) x) z ∈ square a (L^J) then
          ambient ((square a (L^J)).restrict q) ⟨_, h⟩ else 0)) : ℂ) = _
  rw [hy, profileMean_sum (Nat.pow_pos (NeZero.pos L)), Finset.sum_mul]

private theorem centre_mem {R s : ℕ} (a : Site R R) (hs : 0 < s) :
    a ∈ square a s := by
  rw [MobNested.square_image]
  refine Finset.mem_image.mpr ⟨(⟨0,hs⟩,⟨0,hs⟩), Finset.mem_univ _, ?_⟩
  simp [mobSite, ← Prod.zero_eq_mk]

/-- Sum the intermediate estimates before conditioning, retaining the small spin amplitude. -/
theorem full_value_bound {R n s d e m : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (hβ : 0 ≤ β) (a : Site R R) (hs : 0 < s) (hd : 0 < d) (he : 0 < e)
    (hR : s*d*e ≤ R) (hm : 0 < m) (hev : Even m)
    (c : Site R R → ℂ) (Y : Site R R → Config (Site R R) n → Amb n)
    (hY : ∀ a', Continuous (Y a')) (hyNorm : ∀ a' q, ‖Y a' q‖ ≤ 1)
    {Z α r C B D : ℝ} (hZ : 0 < Z) (hα : 1/2 ≤ α) (hr : 0 < r)
    (hC : 0 < C) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hsize : s*d = 1 ∨ (s*d : ℕ) ≤ r / B^2)
    (hc : MobProfileBound (square a (s*d*e)) r C (s*d*e : ℕ) c)
    (hrad : ∀ a', eLpNorm (fun q => α • mobMean Z (square a' (s*d)) q -
      mobAverage a' s d (fun a'' => Y a'' q)) (m : ℝ≥0∞) (torusLaw β R R n) ≤
        ENNReal.ofReal (D/B^4)) :
    eLpNorm (fun q : Config (Site R R) n => (∑ x : MobOffset (s*d*e),
      c (mobSite a x) * (firstCoord (q (mobSite a x) : Amb n) : ℂ)) -
      (Z / α : ℝ) * fineValue (s := s) (d := d*e) a c Y q)
      (m : ℝ≥0∞) (torusLaw β R R n) ≤
      ENNReal.ofReal (16*C*(1+D)*Z*((s*d*e : ℕ) : ℝ)/B^2) := by
  let μ := torusLaw β R R n
  let ell : ℝ := (s*d*e : ℕ)
  let W : ℝ := ((s*d : ℕ) : ℝ)^2
  let δ := 2*C/(ell*B^2)
  let G := C/ell
  let M := 2*(1+D)
  let E := D/B^4
  have hell : 0 < ell := by
    dsimp [ell]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hs hd) he
  have hα' : 0 < α := by linarith
  have hB' : 0 < B := by linarith
  have hp : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hR' : s*d ≤ R := (Nat.le_mul_of_pos_right _ he).trans hR
  have hratio : Z/α ≤ 2*Z := by
    rw [div_le_iff₀ hα']
    nlinarith
  have hE : E ≤ D / B^2 := by
    unfold E
    gcongr
    nlinarith [sq_nonneg (B^2-1), pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hB 2]
  have hE' : E ≤ D := hE.trans (div_le_self hD (by nlinarith))
  let err (x : MobOffset e) (q : Config (Site R R) n) :=
    (∑ z : MobOffset (s*d), c (mobSite (corner a (s*d) x) z) *
      (firstCoord (q (mobSite (corner a (s*d) x) z) : Amb n) : ℂ)) -
      (Z/α : ℝ) * fineValue (s := s) (d := d) (corner a (s*d) x) c Y q
  have herr (x : MobOffset e) : eLpNorm (err x) (m : ℝ≥0∞) μ ≤
      ENNReal.ofReal (16*C*(1+D)*Z*W/(ell*B^2)) := by
    let a' := corner a (s*d) x
    have hsub := child_subset (s := s*d) a x
    have hosc := profile_oscillation a' _ hsub c hr hell hB' hC.le hc hsize
    have hc' : ‖c a'‖ ≤ G := (le_div_iff₀ hell).mpr (by
      rw [mul_comm]
      exact hc.1 a' (hsub (centre_mem a' (Nat.mul_pos hs hd))))
    have hmean := spin_sum_of_radial hn β a' hs hd hR' hZ hα' hp Y hY hyNorm
      (by positivity : 0 ≤ E) (hrad a')
    have hmean' : (Z/α)*W*(1+E) ≤ Z*W*M := by
      calc
        _ ≤ (2*Z)*W*(1+D) := by gcongr
        _ = _ := by unfold M; ring
    have h := intermediate_value_bound hn β hβ a' hs hd hR' hm hev c Y hY hyNorm
      hZ hα' (by positivity : 0 ≤ δ) (by positivity : 0 ≤ M)
      (by positivity : 0 ≤ E) (by positivity : 0 ≤ G) hc' hosc
      (hmean.trans (ENNReal.ofReal_le_ofReal hmean')) (hrad a')
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change 2*δ*(Z*W*M) + Z/α*W*δ + G*(Z/α*W*E) ≤ _
    calc
      _ ≤ 2*δ*(Z*W*M) + (2*Z)*W*δ + G*((2*Z)*W*(D/B^2)) := by gcongr
      _ = (12+10*D)*C*Z*W/(ell*B^2) := by
        unfold δ G M
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h : 12 + 10*D ≤ 16*(1+D) := by linarith
        calc
          _ ≤ (16*(1+D))*C*Z*W := by gcongr
          _ = _ := by ring
  have hsum := sum_Lp_bound μ hp err (fun _ => 16*C*(1+D)*Z*W/(ell*B^2))
    (fun _ => by positivity) herr
  have hEq : (fun q : Config (Site R R) n => (∑ x : MobOffset (s*d*e),
      c (mobSite a x) * (firstCoord (q (mobSite a x) : Amb n) : ℂ)) -
      (Z / α : ℝ) * fineValue (s := s) (d := d*e) a c Y q) = fun q => ∑ x, err x q := by
    funext q
    unfold err fineValue
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (∑ x : MobOffset e, ∑ z : MobOffset (s*d),
        c (mobSite (corner a (s*d) x) z) *
          (firstCoord (q (mobSite (corner a (s*d) x) z) : Amb n) : ℂ)) =
        ∑ x : MobOffset (s*d*e), c (mobSite a x) *
          (firstCoord (q (mobSite a x) : Amb n) : ℂ) from
      MobNested.nested_sum a (fun x => c x * (firstCoord (q x : Amb n) : ℂ))]
    rw [corner_sum a (fun a' => ∑ z : MobOffset s,
      c (mobSite a' z) * (firstCoord (Y a' q) : ℂ))]
  rw [hEq]
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, W, ell]
  push_cast
  field_simp
  ring_nf
  exact le_rfl

/-- The conditional error is continuous on each box for smooth cell directions. -/
theorem trial_error_continuous {R n L J k : ℕ} [NeZero L] [NeZero R]
    (a : Site R R) (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ) (S : ℝ)
    (c : Site R R → ℂ)
    (hY : Continuous (mobDirection (n := n) (L := L) ρ c₀ B k)) :
    let Q := square a (L^J)
    Continuous (fun q : Config Q n => mobTrialWave Q c q -
      mobTrialDirection (L := L) ρ c₀ B k (L^(J-k)) S a Q c (ambient q)) := by
  dsimp only
  apply Continuous.sub
  · unfold mobTrialWave
    exact continuous_finsetSum _ fun x _ => continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_firstCoord.comp
        (continuous_subtype_val.comp (continuous_apply x))))
  · unfold mobTrialDirection
    dsimp only
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro x _
    apply Continuous.const_mul
    apply Complex.continuous_ofReal.comp
    apply continuous_firstCoord.comp
    apply hY.comp
    apply continuous_pi
    intro z
    split_ifs
    · exact continuous_subtype_val.comp (continuous_apply _)
    · exact continuous_const

/-- The final normalization of the full-law value bound, with its conditional envelope. -/
theorem local_value_estimate {R n L J i k m : ℕ} [NeZero L] [NeZero R]
    (hn : 3 ≤ n) (hki : k ≤ i) (hiJ : i ≤ J) (hR : L^J ≤ R)
    (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) (B : ℕ → ℝ)
    (hB : 1 ≤ B J) (hBk : B J ≤ B k) (K : ℝ) (hK : 1 ≤ K) (hcomp : B k ≤ K * B J)
    (hsize : i = 0 ∨ (L : ℝ)^i ≤ r / (B J)^2)
    (ρ : ℝ → ℝ) (c₀ α C D p : ℝ) (hα : 1/2 ≤ α) (hC : 0 < C)
    (hD : 0 ≤ D) (hp : 2 ≤ p) (hm : 0 < m) (hev : Even m) (hpm : p ≤ m)
    (hY : Continuous (mobDirection (n := n) (L := L) ρ c₀ B k))
    (hyNorm : ∀ q : Config (MobOffset (L^k)) n,
      ‖mobDirection (L := L) ρ c₀ B k (ambient q)‖ ≤ 1)
    (hrad : ∀ a' : Site R R, eLpNorm (fun q =>
      α • mobMean (mobAmplitude n β (B k)) (square a' (L^i)) q -
        mobAverage a' (L^k) (L^(i-k)) (fun a'' =>
          mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a'' q))))
      (m : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (D/(B J)^4))
    (a : Site R R) (c b : Site R R → ℂ)
    (hc : MobProfileBound (square a (L^J)) r C (L^J : ℕ) c) :
    MobExteriorBound (n := n) β (square a (L^J)) p
      ((16*C*(1+D)*K)*((L : ℝ)^J/(r*(B J)^(3/2 : ℝ))))
      (MobTrialEstimate.At .value (L := L) ρ c₀ β r
        (mobAmplitude n β (B k)/α) B J k a b c) := by
  let s := L^k
  let d := L^(i-k)
  let e := L^(J-i)
  have hsd : s*d = L^i := by
    unfold s d
    rw [← pow_add, Nat.add_sub_of_le hki]
  have hde : d*e = L^(J-k) := by
    unfold d e
    rw [← pow_add, show i-k+(J-i) = J-k by omega]
  have hsde : s*d*e = L^J := by
    rw [hsd]
    unfold e
    rw [← pow_add, Nat.add_sub_of_le hiJ]
  let Z := mobAmplitude n β (B k)
  have hZ := mobAmplitude_pos (n := n) hβ (by linarith : 0 < B k)
  let Y (a' : Site R R) (q : Config (Site R R) n) :=
    mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a' q))
  have hsize' : s*d = 1 ∨ (s*d : ℕ) ≤ r/(B J)^2 := by
    rw [hsd]
    rcases hsize with rfl | h
    · simp
    · right
      exact_mod_cast h
  have hrad' : ∀ a' : Site R R, eLpNorm (fun q =>
      α • mobMean Z (square a' (s*d)) q - mobAverage a' s d (fun a'' => Y a'' q))
      (m : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (D/(B J)^4) := by
    intro a'
    rw [hsd]
    exact hrad a'
  have hfull := full_value_bound (s := s) (d := d) (e := e) (by omega : 0 < n) β hβ.le a
    (Nat.pow_pos (NeZero.pos L)) (Nat.pow_pos (NeZero.pos L))
    (Nat.pow_pos (NeZero.pos L)) (hsde ▸ hR) hm hev c Y
    (fun a' => hY.comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply (mobSite a' x))))
    (fun a' q => hyNorm (mobCellSpins a' q)) hZ hα hr hC hB hD hsize'
    (hsde ▸ hc) hrad'
  rw [hsde, hde] at hfull
  let Q := square a (L^J)
  let g (q : Config Q n) := mobTrialWave Q c q -
    mobTrialDirection (L := L) ρ c₀ B k (L^(J-k)) (Z/α) a Q c (ambient q)
  have hg : Continuous g := trial_error_continuous a ρ c₀ B (Z/α) c hY
  let ξ := Real.sqrt ((β/r^2)/mobilityScale n β (B J))
  let D₀ := 16*C*(1+D)*Z*((L^J : ℕ) : ℝ)/(B J)^2
  have hfull' : eLpNorm (fun q => g (Q.restrict q)) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal D₀ := by
    let := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
    have hpm' : ENNReal.ofReal p ≤ (m : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hpm
    refine (eLpNorm_le_eLpNorm_of_exponent_le hpm').trans ?_
    simp only [g, Q, trial_error_eq (hki.trans hiJ) hR]
    exact hfull
  have hξ := value_scale hn hβ hr (by linarith : 0 < B J) hK hBk hcomp
  have hbound : ξ * D₀ ≤ (16*C*(1+D)*K) * ((L : ℝ)^J/(r*(B J)^(3/2 : ℝ))) := by
    have hB' : 0 < B J := by linarith
    calc
      _ = (ξ*Z) * (16*C*(1+D)*((L^J : ℕ) : ℝ)/(B J)^2) := by unfold D₀; ring
      _ ≤ (K*Real.sqrt (B J)/r) * (16*C*(1+D)*((L^J : ℕ) : ℝ)/(B J)^2) :=
        mul_le_mul_of_nonneg_right hξ (by positivity)
      _ = _ := by
        have heq : (B J)^(3/2 : ℝ) * Real.sqrt (B J) = (B J)^2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB', show (3/2 : ℝ)+1/2=2 by norm_num]
          norm_num
        push_cast
        field_simp
        rw [show Real.sqrt (B J) * (L : ℝ)^J * (B J)^(3/2 : ℝ) =
          (L : ℝ)^J * ((B J)^(3/2 : ℝ) * Real.sqrt (B J)) by ring, heq]
  obtain ⟨F, hF, heF, hFn, hFa⟩ := conditional_value_bound (by omega : 0 < n)
    β Q p ξ D₀ hp (Real.sqrt_nonneg _) g hg hfull'
  exact ⟨F, hF, heF, hFn.trans (ENNReal.ofReal_le_ofReal hbound), hFa⟩

end SigmaModel.MobTrialValueTools
