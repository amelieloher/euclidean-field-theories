module

public import SigmaModel.Statements.Ends.Selection
public import SigmaModel.Proofs.Ends.SeedSquare.Search
public import SigmaModel.Proofs.Ends.SeedSquare.Boundary
public import SigmaModel.Proofs.Moves.Caps.MassSquare
public import SigmaModel.Proofs.Compact.Profiles.Penalty
public import SigmaModel.Proofs.Ends.MassFill.Penalty
public import SigmaModel.Proofs.Compact.Increment.Closed.CompactEnergyIncrement
public import SigmaModel.Proofs.Replace.Annular.EnergyBounds
public import SigmaModel.Proofs.Replace.Annular.Geometry
public import SigmaModel.Proofs.Replace.Annular.Scales
public import SigmaModel.Proofs.Replace.Integrability.Geometry

/-! # CompactMassFill (P2:L1651–1669). Square choice, power balance and unit drop. -/

public section

namespace SigmaModel.CompactMassFill

open Compact Replace Filter

private theorem fill_ratio {l m a S M N Mstar ρ : ℝ}
    (hl : 0 < l) (hm : 0 ≤ m) (hml : m ≤ 3*l)
    (ha : 0 < a) (hS : 0 ≤ S) (hSa : S ≤ 2*N*a/l)
    (hM : 0 < M) (hN : 0 < N) (hMstar : 0 < Mstar)
    (hmass : Mstar*l^(2-p) ≤ a)
    (hratio : (M/4)*3^(1/p)*(2*N)^(1-1/p)*Mstar^(-1/p) ≤ ρ) :
    (M/4)*m^(1/p)*S^(1-1/p) ≤ ρ*a := by
  have hp₁ : 0 ≤ 1/p := by norm_num [p]
  have hp₂ : 0 ≤ 1-1/p := by norm_num [p]
  have hquot : l^(2-p)/a ≤ Mstar⁻¹ := by
    rw [div_le_iff₀ ha, inv_mul_eq_div, le_div_iff₀ hMstar]
    simpa [mul_comm] using hmass
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ l^(2-p)/a) hquot hp₁
  rw [← Real.rpow_neg_one, ← Real.rpow_mul hMstar.le,
    show (-1 : ℝ) * (1/p) = -1/p by ring] at hr
  calc
    _ ≤ (M/4)*(3*l)^(1/p)*(2*N*a/l)^(1-1/p) := by
      gcongr
    _ = (M/4)*3^(1/p)*(2*N)^(1-1/p)*((l^(2-p)/a)^(1/p))*a := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) hl.le,
        Real.div_rpow (by positivity : 0 ≤ 2*N*a) hl.le,
        Real.mul_rpow (by positivity : 0 ≤ 2*N) ha.le,
        Real.div_rpow (Real.rpow_nonneg hl.le _) ha.le, ← Real.rpow_mul hl.le,
        show (2*N)^(1-1/p)*a^(1-1/p) / l^(1-1/p) =
          (2*N)^(1-1/p)*a^(1-1/p) * l^(-(1-1/p)) by rw [Real.rpow_neg hl.le, div_eq_mul_inv],
        show l^((2-p)*(1/p))/a^(1/p) =
          l^((2-p)*(1/p))*a^(-(1/p)) by rw [Real.rpow_neg ha.le, div_eq_mul_inv]]
      have he : l^(1/p) * l^(-(1-1/p)) = l^((2-p)*(1/p)) := by
        rw [← Real.rpow_add hl]
        congr 1
        norm_num [p]
      have h'a : a^(- (1/p)) * a = a^(1-1/p) := by
        nth_rw 2 [← Real.rpow_one a]
        rw [← Real.rpow_add ha]
        congr 1
        ring
      rw [← he, ← h'a]
      ring
    _ ≤ (M/4)*3^(1/p)*(2*N)^(1-1/p)*Mstar^(-1/p)*a := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio ha.le

private theorem penalty_drop {R : ℕ} [NeZero R] (d : Tests) (q v : Config (Site R R) 3)
    (P : Finset (Site R R)) (hv : ∀ z ∉ P, v z = q z)
    {c C err : ℝ} (hζ : 0 ≤ d.ζ)
    (hprofile : ∀ t ≥ 0, c*d.δ^(-1/4:ℝ)*t^p - err*d.δ ≤ d.B d.δ t ∧
      d.B d.δ t ≤ C*d.δ^(-1/4:ℝ)*t^p) :
    Replace.lambda d * (c*replacementPower q P - C*replacementPower v P) -
      d.ζ*err*d.δ*(touchingBonds P).card ≤ d.V q - d.V v := by
  let S := touchingBonds P
  have hcancel : d.V q - d.V v =
      d.ζ*((∑ e ∈ S, d.B d.δ (chord q e)) - ∑ e ∈ S, d.B d.δ (chord v e)) := by
    unfold Tests.V
    rw [← mul_sub]
    congr 1
    apply sdiff_sum_eq
    intro e he
    have hend : e.1 ∉ P ∧ e.tip ∉ P := by
      simpa [S, touchingBonds, not_or] using he
    rw [show chord v e = chord q e by unfold chord; rw [hv _ hend.1, hv _ hend.2]]
  have hlo : c*d.δ^(-1/4:ℝ)*replacementPower q P - err*d.δ*S.card ≤
      ∑ e ∈ S, d.B d.δ (chord q e) := by
    calc
      _ = ∑ e ∈ S, (c*d.δ^(-1/4:ℝ)*chord q e ^ p - err*d.δ) := by
        simp only [replacementPower, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, S]
        ring
      _ ≤ _ := Finset.sum_le_sum fun e _ => (hprofile (chord q e) (norm_nonneg _)).1
  have hup : (∑ e ∈ S, d.B d.δ (chord v e)) ≤ C*d.δ^(-1/4:ℝ)*replacementPower v P := by
    rw [replacementPower, Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (hprofile (chord v e) (norm_nonneg _)).2
  rw [hcancel, Replace.lambda]
  linear_combination mul_le_mul_of_nonneg_left (sub_le_sub hlo hup) hζ

private theorem mass_constant {M N ρ : ℝ} (hM : 0 < M) (hN : 0 < N) (hρ : 0 < ρ) :
    ∃ Mstar : ℝ, 0 < Mstar ∧ (M/4)*3^(1/p)*(2*N)^(1-1/p)*Mstar^(-1/p) ≤ ρ := by
  let K := (M/4)*3^(1/p)*(2*N)^(1-1/p)
  have hK : 0 < K := by dsimp [K]; positivity
  have ht := tendsto_rpow_neg_atTop (show 0 < 1/p by norm_num [p])
  obtain ⟨b, hb⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (div_pos hρ hK)))
  refine ⟨max 1 b, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  have h := hb (max 1 b) (le_max_right _ _)
  change (max 1 b)^(-(1/p)) < ρ/K at h
  rw [show -(1/p:ℝ) = -1/p by ring] at h
  exact ((lt_div_iff₀' hK).mp h).le

private theorem rate_threshold {Mstar a T : ℝ} (hMstar : 0 < Mstar) (ha : 0 < a)
    (hT : 0 < T) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1/2 ∧ ∀ ω, 0 < ω → ω ≤ ω₀ →
      let l := ⌊1/ω⌋₊
      2 ≤ l ∧ Mstar*(l:ℝ)^(2-p) ≤ a*T := by
  have ht := tendsto_rpow_neg_atTop (show 0 < p-2 by norm_num [p])
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (div_pos (mul_pos ha hT) hMstar)))
  obtain ⟨J, hJ⟩ := exists_nat_gt b
  let K := J+2
  let ω₀ : ℝ := 1 / ((K:ℝ)+2)
  have hK : (2:ℝ) ≤ K := by dsimp [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hω₀ : 0 < ω₀ := by dsimp [ω₀]; positivity
  refine ⟨ω₀, hω₀, ?_, ?_⟩
  · dsimp [ω₀]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  intro ω hω hωle
  have h : (K:ℝ) ≤ 1/ω := by
    have hi := one_div_le_one_div_of_le hω hωle
    simp [ω₀] at hi
    rw [one_div]
    linarith
  have hfloor := (Nat.le_floor h : K ≤ ⌊1/ω⌋₊)
  dsimp only
  refine ⟨by dsimp [K] at hfloor; omega, ?_⟩
  have hb' : b ≤ (⌊1/ω⌋₊ : ℕ) := by
    refine hJ.le.trans ?_
    exact_mod_cast (show J ≤ ⌊1/ω⌋₊ by dsimp [K] at hfloor; omega)
  have hh := hb _ hb'
  change (⌊1/ω⌋₊ : ℕ) ^ (-(p-2)) < a*T/Mstar at hh
  rw [show -(p-2) = 2-p by ring] at hh
  exact ((lt_div_iff₀' hMstar).mp hh).le

private theorem delta_threshold (l : ℕ) {A g B : ℝ} (hA : 0 < A) (D : ℕ)
    (hg : 0 < g) (hB : 0 < B) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ s : ℕ, (s:ℝ) ≤ A*(1+|Real.log δ|)^D →
        (l:ℝ) ≤ δ^(-5/4:ℝ) ∧ B*((l+s+1:ℕ):ℝ)^3 ≤ g*δ^(-1/4:ℝ) := by
  have hε : 0 < min 1 (g/B) := lt_min zero_lt_one (div_pos hg hB)
  obtain ⟨b, hb, hsmall⟩ := log_poly_small (A+l) (by positivity) D hε
  refine ⟨min 1 b, lt_min zero_lt_one hb, min_le_left _ _, ?_⟩
  intro δ hδ hδ₀ s hs
  have hδ₁ := hδ₀.trans (min_le_left _ _)
  have hp : 1 ≤ (1+|Real.log δ|)^D := one_le_pow₀ (by linarith [abs_nonneg (Real.log δ)])
  have hsl : (s:ℝ)+l ≤ (A+l)*(1+|Real.log δ|)^D := by
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) l)]
  have he := hsmall δ ((s:ℝ)+l) hδ (hδ₀.trans (min_le_right _ _))
    (show 0 ≤ (s:ℝ)+l by positivity) hsl
  let Q : ℝ := (l:ℝ)+s+1
  have he' : δ^(1/4:ℝ)*Q^4 ≤ min 1 (g/B) := by
    convert he using 1
    simp only [Q]
    ring
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) l]
  have hQ₄ : Q^3 ≤ Q^4 := by
    calc
      _ = Q^3*1 := (mul_one _).symm
      _ ≤ Q^3*Q := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring
  have hlQ : (l:ℝ) ≤ Q^4 := by
    refine (show (l:ℝ) ≤ Q by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) s]).trans ?_
    simpa using pow_le_pow_right₀ hQ (show 1 ≤ (4:ℕ) by norm_num)
  have hpow : 0 < δ^(1/4:ℝ) := by positivity
  have hinv : δ^(-1/4:ℝ) = (δ^(1/4:ℝ))⁻¹ := by
    rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hδ.le]
  constructor
  · rw [mul_comm] at he'
    have hrad := (le_div_iff₀ hpow).mpr
      ((mul_le_mul_of_nonneg_right hlQ hpow.le).trans (he'.trans (min_le_left _ _)))
    rw [one_div, ← hinv] at hrad
    exact hrad.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by norm_num))
  · push_cast
    change B*Q^3 ≤ _
    have hg' := (mul_le_mul_of_nonneg_left hQ₄ hpow.le).trans
      (he'.trans (min_le_right _ _))
    rw [← le_div_iff₀' hpow] at hg'
    calc
      _ ≤ B*((g/B)/(δ^(1/4:ℝ))) := mul_le_mul_of_nonneg_left hg' hB.le
      _ = g*δ^(-1/4:ℝ) := by rw [hinv]; field_simp

private structure FilledSquare {R : ℕ} [NeZero R] (q v : Config (Site R R) 3)
    (y : Site R R) (l m : ℕ) (ρ τ : ℝ) : Prop where
  agrees : ∀ z ∉ ball y (m-1), v z = q z
  oldChord : ∀ e, chord q e ≤ τ/16
  newChord : ∀ e, chord v e ≤ τ/16
  oldPower : squarePower q y l ≤ replacementPower q (ball y (m-1))
  newPower : replacementPower v (ball y (m-1)) ≤ ρ*squarePower q y l
  cardBound : ((touchingBonds (ball y (m-1))).card : ℝ) ≤ 162*(l:ℝ)^2

private theorem filled_square
    {M Mstar N ρ ω T τ : ℝ} (hM : 10 < M) (hfill : CompactReplaceFillAt (M/4))
    (hMstar : 0 < Mstar) (hN : 0 < N) (hT : 0 < T)
    (hratio : (M/4)*3^(1/p)*(2*N)^(1-1/p)*Mstar^(-1/p) ≤ ρ)
    (hchart : M*(8*T)^(1/p) < τ/16) {R l : ℕ} [NeZero R]
    (hl : 2 ≤ l) (hR : 16*l+3 ≤ R)
    (q : Config (Site R R) 3) (hcut : Ecut ω q ≤ 6*T) (y : Site R R)
    (hmass : Mstar*(l:ℝ)^(2-p) ≤ squarePower q y l)
    (hrat : squarePower q y (4*l) ≤ 2*N*squarePower q y l) :
    ∃ m : ℕ, 2*l ≤ m ∧ m ≤ 3*l ∧ ∃ v, FilledSquare q v y l m ρ τ := by
  obtain ⟨m, hml, hmu, hboundaryPower, hOld, hNew⟩ := CompactMassBoundary.proof R l hl hR q y
  obtain ⟨v, hv, hmax, henergy⟩ := hfill R m (by omega) (by omega) y q
  have hb : ∀ e, chord q e ≤ (8*T)^(1/p) :=
    CompactMargins.chord_le_of_Ecut q ω (hcut.trans (by linarith))
  have hB : 0 ≤ (8*T)^(1/p) := by positivity
  have hq : ∀ e, chord q e ≤ τ/16 := fun e =>
    (hb e).trans ((le_mul_of_one_le_left hB (by linarith : 1 ≤ M)).trans hchart.le)
  have hv' : ∀ e, chord v e ≤ τ/16 := by
    intro e
    by_cases he : e ∈ insideBonds (ball y m)
    · exact (hmax _ hB (fun e _ => hb e) e he).trans
        ((mul_le_mul_of_nonneg_right (by linarith : M/4 ≤ M) hB).trans hchart.le)
    · rw [chord_eq_outside_inner y m (by omega) q v hv e he]
      exact hq e
  have hsum : squarePower q y l = ∑ e ∈ insideBonds (ball y l), chord q e ^ p := by
    rw [squarePower, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp [insideBonds]) (fun _ _ => rfl)
  have hcard := Replace.Integrability.insideBonds_card_le y
    (t := (m:ℝ)) (by exact_mod_cast (show 1 ≤ m by omega))
  rw [radius, Nat.floor_natCast] at hcard
  have hml' : (m:ℝ) ≤ 3*(l:ℝ) := by exact_mod_cast hmu
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  refine ⟨m, hml, hmu, v, ⟨hv, hq, hv', ?_, ?_, ?_⟩⟩
  · rw [hsum, replacementPower]
    exact Finset.sum_le_sum_of_subset_of_nonneg hOld
      (fun e _ _ => Real.rpow_nonneg (show 0 ≤ chord q e from norm_nonneg _) _)
  · unfold replacementPower
    have he := (henergy p (Or.inr rfl)).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (show 0 ≤ M/4 by linarith))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hNew
      (fun e _ _ => Real.rpow_nonneg (show 0 ≤ chord v e from norm_nonneg _) _)).trans
        (he.trans ?_)
    rw [← mul_assoc]
    apply fill_ratio hl' (by positivity) hml' _ _ _ (by linarith) hN hMstar hmass hratio
    · exact (show 0 < Mstar*(l:ℝ)^(2-p) by positivity).trans_le hmass
    · exact Finset.sum_nonneg fun e _ =>
        Real.rpow_nonneg (show 0 ≤ chord q e from norm_nonneg _) _
    · exact hboundaryPower.trans (div_le_div_of_nonneg_right hrat hl'.le)
  · calc
      _ ≤ ((insideBonds (ball y m)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hNew
      _ ≤ 18*(m:ℝ)^2 := hcard
      _ ≤ 18*(3*(l:ℝ))^2 := by gcongr
      _ = _ := by ring

private theorem power_margins {R : ℕ} [NeZero R] {q v : Config (Site R R) 3}
    {y : Site R R} {l m : ℕ} {ρ τ c C a : ℝ}
    (hv : FilledSquare q v y l m ρ τ) (ha : a ≤ squarePower q y l)
    (hA : 0 ≤ squarePower q y l) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hr₁ : C*ρ ≤ c/2) (hr₂ : Real.exp 6*ρ ≤ Real.exp (-6)/2) :
    c*a/2 ≤ c*replacementPower q (ball y (m-1)) - C*replacementPower v (ball y (m-1)) ∧
    replacementBalance q v (ball y (m-1)) ≤ -2*(Real.exp (-6)*a/4) := by
  have ho := hv.oldPower
  have hn := hv.newPower
  constructor
  · linarith [mul_le_mul_of_nonneg_left ho hc, mul_le_mul_of_nonneg_left ha hc,
      mul_le_mul_of_nonneg_left hn hC, mul_le_mul_of_nonneg_right hr₁ hA]
  · unfold replacementBalance
    linarith [mul_le_mul_of_nonneg_left ho (Real.exp_nonneg (-6)),
      mul_le_mul_of_nonneg_left ha (Real.exp_nonneg (-6)),
      mul_le_mul_of_nonneg_left hn (Real.exp_nonneg 6), mul_le_mul_of_nonneg_right hr₂ hA]

private theorem unit_drop {R : ℕ} [NeZero R] {q v : Config (Site R R) 3}
    {y : Site R R} {l m s₀ : ℕ} {ρ τ c C a B err : ℝ}
    (hv : FilledSquare q v y l m ρ τ) (d : Tests) (U : Config (Site R R) 3 → ℝ)
    (hζ : 0 ≤ d.ζ) (herr : 0 ≤ err)
    (hprofile : ∀ t ≥ 0, c*d.δ^(-1/4:ℝ)*t^p - err*d.δ ≤ d.B d.δ t ∧
      d.B d.δ t ≤ C*d.δ^(-1/4:ℝ)*t^p)
    (hpower : c*a/2 ≤ c*replacementPower q (ball y (m-1)) -
      C*replacementPower v (ball y (m-1)))
    (hU : |U v - U q| ≤ B*((l+s₀+1:ℕ):ℝ)^3) (hδpos : 0 < d.δ) (hδ : d.δ ≤ 1)
    (hbudget : 1 + B*((l+s₀+1:ℕ):ℝ)^3 + 162*err*d.ζ*(l:ℝ)^2 ≤
      d.ζ*c*a/2*d.δ^(-1/4:ℝ)) :
    spinEnergy d U v ≤ spinEnergy d U q - 1 := by
  have hp := penalty_drop d q v _ hv.agrees hζ hprofile
  have hlambda : 0 ≤ Replace.lambda d := mul_nonneg hζ (Real.rpow_nonneg hδpos.le _)
  have hs := mul_le_mul_of_nonneg_left hpower hlambda
  have hcard : d.ζ*err*d.δ*(touchingBonds (ball y (m-1))).card ≤ 162*err*d.ζ*(l:ℝ)^2 := by
    calc
      _ ≤ d.ζ*err*1*(touchingBonds (ball y (m-1))).card := by gcongr
      _ ≤ d.ζ*err*1*(162*(l:ℝ)^2) := by gcongr; exact hv.cardBound
      _ = _ := by ring
  unfold Replace.lambda at hp hs
  unfold spinEnergy
  linarith [(abs_le.mp hU).2]

/-- P2:L1651–1669. A single filling gives the unit drop and the power balance. -/
theorem proof : CompactMassFill.Stmt := by
  intro M hM hfill π
  obtain ⟨c, Cp, H, _, hc, hCp, hH, _, _, _, _, hprofile⟩ := CompactPenaltyProfile.proof π
  obtain ⟨ah, hah, Nh, hNh, hhigh⟩ := CompactMassSquare.proof
  obtain ⟨K₀, _, hhigh⟩ := hhigh 1 zero_lt_one le_rfl
  obtain ⟨Ns, hNs, hseed⟩ := CompactMassSeedSquare.proof
  let N := max Nh Ns
  have hN : 0 < (N:ℝ) := by
    exact_mod_cast (hNh.trans_le (le_max_left Nh Ns))
  let ρ := min (c/(2*Cp)) (Real.exp (-6)/(2*Real.exp 6))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hr₁ : Cp*ρ ≤ c/2 := by
    have h := (le_div_iff₀ (show 0 < 2*Cp by positivity)).mp (min_le_left _ _ : ρ ≤ _)
    linarith
  have hr₂ : Real.exp 6*ρ ≤ Real.exp (-6)/2 := by
    have h := (le_div_iff₀ (show 0 < 2*Real.exp 6 by positivity)).mp
      (min_le_right _ _ : ρ ≤ _)
    linarith
  obtain ⟨Mstar, hMstar, hratio⟩ := mass_constant (show 0 < M by linarith) hN hρ
  refine ⟨Mstar, hMstar, ?_⟩
  intro C cr cstar Cstar csp agr hC hcr _hcs hCstar hcsp hagr
  obtain ⟨B, _, τ₀, hB, _, hτ₀, hτ₀₁, hInc⟩ :=
    CompactEnergyIncrement.proof 3 (by decide) C cr Cstar csp agr hC hcr hCstar hcsp hagr
  obtain ⟨_, _, hInc⟩ := hInc 1 zero_lt_one
  refine ⟨τ₀, hτ₀, hτ₀₁, ?_⟩
  intro ζ τ hζ _hζ₁ hτ hτle T hT hchart
  obtain ⟨ω₀, hω₀, hω₀₂, hrate⟩ := rate_threshold hMstar hah hT
  refine ⟨ω₀, hω₀, hω₀₂, ?_⟩
  intro ω hω hωle
  let l := ⌊1/ω⌋₊
  let a : ℝ := Mstar*(l:ℝ)^(2-p)
  have ⟨hl, hthreshold⟩ : 2 ≤ l ∧ a ≤ ah*T := hrate ω hω hωle
  have ha : 0 < a := by
    have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
    dsimp [a]
    positivity
  obtain ⟨ks, _, hseed⟩ :=
    hseed ω T a hω (hωle.trans_lt hω₀₂) hT ha
  let kh := (K₀+1)*(l+1)
  let k := ks+4*l+kh
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  intro A hA D
  let err := c*H^p
  have herr : 0 < err := by dsimp [err]; positivity
  obtain ⟨δ₀, hδ₀, hδ₀₁, hdelta⟩ := delta_threshold l hA D
    (g := ζ*c*a/2) (B := 1+B+162*err*ζ) (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀, hδ₀₁, ?_⟩
  intro d hd hπ hdζ hdτ _hdT _hdr hdδ s₀ R _ hs hside hsize U K hU hK hquad hmatch q hcut x hx
  have hδ := delta_pos hd
  have hδ₁ := hdδ.trans hδ₀₁
  obtain ⟨hlδ, hbudget⟩ := hdelta d.δ hδ hdδ s₀ hs
  have hR : 2000*(l+s₀+1) ≤ R := by
    have hR' : (2000:ℝ)*((l:ℝ)+s₀+1) ≤ R := by linarith
    exact_mod_cast hR'
  have hsearch : ∃ y ∈ ball x k,
      a ≤ squarePower q y l ∧ squarePower q y (4*l) ≤ 2*(N:ℝ)*squarePower q y l := by
    have widen {b : ℕ} (hb : b ≤ k) {N' : ℕ} (hN' : N' ≤ N)
        (h : ∃ y ∈ ball x b, a ≤ squarePower q y l ∧
          squarePower q y (4*l) ≤ 2*(N':ℝ)*squarePower q y l) :
        ∃ y ∈ ball x k, a ≤ squarePower q y l ∧
          squarePower q y (4*l) ≤ 2*(N:ℝ)*squarePower q y l := by
      obtain ⟨y, hy, hy₁, hy₂⟩ := h
      exact ⟨y, ball_mono_radius x hb hy, hy₁, hy₂.trans (by
        have hn : (N':ℝ) ≤ N := by exact_mod_cast hN'
        gcongr
        exact ha.le.trans hy₁)⟩
    rcases hx with hh | hs'
    · have hperiod : 100*(K₀+1)*(l+1) ≤ R := by
        rw [Nat.mul_assoc]
        exact (Nat.mul_le_mul_left 100 (show kh ≤ k+1 by dsimp [k]; omega)).trans hsize
      obtain ⟨y, hy, hy₁, hy₂⟩ := hhigh ω hω (by simpa only [one_div] using hl)
        T hT 3 R (by decide) hperiod q x hh hcut
      refine widen (b := K₀*l) ?_ (le_max_left _ _) ⟨y, hy, ?_, hy₂⟩
      · have hb := Nat.mul_le_mul (show K₀ ≤ K₀+1 by omega) (show l ≤ l+1 by omega)
        exact hb.trans (show kh ≤ k by dsimp [k]; omega)
      · exact hthreshold.trans (by simpa only [one_pow, mul_one] using hy₁)
    · exact widen (by dsimp [k]; omega) (le_max_right _ _)
        (hseed R (by dsimp [k] at hsize; omega) q hcut x hs')
  obtain ⟨y, hy, hymass, hyratio⟩ := hsearch
  obtain ⟨m, hm₁, hm₂, v, hv⟩ := filled_square hM hfill hMstar hN hT hratio
    hchart hl (by omega) q hcut y hymass hyratio
  have hqchart : q ∈ chart (τ/8) := fun e => (hv.oldChord e).trans_lt (by linarith)
  have hvchart : v ∈ chart (τ/8) := fun e => (hv.newChord e).trans_lt (by linarith)
  have houtside : ∀ z ∉ ball y (3*l), q z = v z := fun z hz =>
    (hv.agrees z (fun h => hz (ball_mono_radius y (by omega) h))).symm
  have hinc := (hInc τ hτ hτle s₀ R U K hU hK hquad.2.2.2 hmatch l hl hR y q v
    hqchart hvchart houtside).1
  have hU' : |U v - U q| ≤ B*((l+s₀+1:ℕ):ℝ)^3 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hinc
  have hprofile' (t : ℝ) (ht : 0 ≤ t) :
      c*d.δ^(-1/4:ℝ)*t^p - err*d.δ ≤ d.B d.δ t ∧ d.B d.δ t ≤ Cp*d.δ^(-1/4:ℝ)*t^p := by
    have h := (hprofile d.δ hδ).2.1 t ht
    simp only [Tests.B, hπ]
    exact ⟨penalty_lower_with_error π hc.le hH.le hδ ht h.2.2.2, h.2.1⟩
  obtain ⟨hpower, hbalance⟩ := power_margins hv hymass (ha.le.trans hymass) hc.le hCp.le hr₁ hr₂
  have hdrop := unit_drop (s₀ := s₀) hv d U (hdζ ▸ hζ.le) herr.le
    hprofile' hpower hU' hδ hδ₁ (by
      let Q := ((l+s₀+1:ℕ):ℝ)
      have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast (show 1 ≤ l+s₀+1 by omega)
      have hlQ : (l:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast (show l ≤ l+s₀+1 by omega)
      have hpow : (l:ℝ)^2 ≤ Q^3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg l) hlQ 2).trans (pow_le_pow_right₀ hQ (by decide))
      have hone : 1 ≤ Q^3 := one_le_pow₀ hQ
      rw [hdζ]
      refine le_trans ?_ hbudget
      change 1+B*Q^3+162*err*ζ*(l:ℝ)^2 ≤ (1+B+162*err*ζ)*Q^3
      linarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 162*err*ζ by positivity)])
  refine ⟨y, hy, m, hm₁, hm₂, v, ⟨hv.agrees, fun e _ => ?_, ?_⟩, hdrop, ?_⟩
  · rw [hdτ]
    exact ⟨hv.oldChord e, hv.newChord e⟩
  · have hδpow : d.δ^20 ≤ 1 := by simpa using pow_le_pow_left₀ hδ.le hδ₁ 20
    linarith
  · simpa only [a, mul_assoc] using hbalance

end SigmaModel.CompactMassFill
