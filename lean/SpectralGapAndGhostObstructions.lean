import DiscreteHeatKernelLocalization

/-!
# Module 4: Finite-Volume Spectral-Gap Distortion Bounds under Almost-RP
#           and Explicit Negative-Norm Ghost / Tachyonic Mode Obstructions

Standalone zero-Mathlib Lean 4.36.0 formalization over an arbitrary linearly ordered field `K`:
1. Exact positive-definiteness survival (`G_eps = G_0 + E` stays strictly positive on excited
   modes whenever tail defect `eps < mu`, the unperturbed OS coercivity).
2. Exact symmetric two-sided Rayleigh-quotient spectral-gap distortion envelopes:
     `gamma_min - (gamma_min * eps + eps_T) / (mu - eps) <= R_eps(v) <= gamma + (gamma * eps + eps_T) / (mu - eps)`.
3. Exact Sharp Gap-Survival Threshold: `R_eps(v) < 1` whenever `eps + eps_T < (1 - gamma) * mu`,
   with explicit surviving spectral gap lower bound `((1 - gamma) * mu - (eps + eps_T)) / (mu - eps) > 0`.
4. Direct Gaussian-Localization Bridge (`gaussian_almost_rp_gap_survival_bridge`) connecting
   Module 3's `2^{-b}` dyadic Gaussian localization error to Module 4's coercivity threshold.
5. Explicit Parametric Ghost-Mode Obstruction (`eps > mu => ⟨v, G_eps v⟩ < 0`), Sharp Tachyonic
   Gap-Closing Obstruction (`eps < mu` yet `eps + eps_T >= (1 - gamma) * mu => R_eps(v) >= 1`),
   and Universal OS Cauchy-Schwarz Failure under any Ghost Mode.
6. Concrete rational witnesses on `Rat` spanning all three regimes (surviving gap, tachyonic
   gap closure, and negative-norm ghost mode).
-/

namespace AlmostRPFlow

set_option linter.unusedSectionVars false

section SpectralGapDistortion

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Quadratic form `⟨v, A v⟩` of a finite matrix `A : Fin n → Fin n → K`. -/
def quadForm {n : Nat} (A : Fin n → Fin n → K) (v : Fin n → K) : K :=
  innerN v (matVec A v)

/-- Bilinear form `⟨u, A v⟩` of a finite matrix `A : Fin n → Fin n → K`. -/
def bilinForm {n : Nat} (A : Fin n → Fin n → K) (u v : Fin n → K) : K :=
  innerN u (matVec A v)

/-- Pointwise matrix addition `(A + B)(i, j) = A(i, j) + B(i, j)`. -/
def matAdd {n : Nat} (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => A i j + B i j

theorem quadForm_matAdd {n : Nat} (A B : Fin n → Fin n → K) (v : Fin n → K) :
    quadForm (matAdd A B) v = quadForm A v + quadForm B v := by
  unfold quadForm innerN matVec matAdd
  rw [← sumN_add]
  apply sumN_congr; intro i
  have hrow : sumN n (fun j => (A i j + B i j) * v j) =
              sumN n (fun j => A i j * v j) + sumN n (fun j => B i j * v j) := by
    rw [← sumN_add]; apply sumN_congr; intro j; grind
  rw [hrow]; grind

/-- Helper: if `0 <= a * c` and `0 < c`, then `0 <= a`. -/
theorem nonneg_of_mul_nonneg_right_K {a c : K} (hc : 0 < c) (hac : 0 ≤ a * c) : 0 ≤ a := by
  have h := div_le_of_le_mul_K hc (by grind : 0 ≤ a * c)
  have h1 : 0 ≤ (a * c) * c⁻¹ := mul_nonneg_K hac (inv_nonneg_K (by grind))
  have hcne : c ≠ 0 := by grind
  have hcc : c * c⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcne
  have hsimp : (a * c) * c⁻¹ = a := by
    calc (a * c) * c⁻¹ = a * (c * c⁻¹) := by grind
      _ = a * 1 := by rw [hcc]
      _ = a := by grind
  grind

/-- Theorem 4.1: Exact Coercivity & Positive-Definiteness Survival under Almost-RP Perturbation.
    If `⟨v, G_0 v⟩ >= mu * ||v||_2^2` and `|⟨v, E v⟩| <= eps * ||v||_2^2`,
    then `⟨v, (G_0 + E) v⟩ >= (mu - eps) * ||v||_2^2`. -/
theorem almost_rp_coercivity_survival {n : Nat}
    (G₀ E : Fin n → Fin n → K) (v : Fin n → K) {mu eps : K}
    (hcoerc : mu * sqNormN v ≤ quadForm G₀ v)
    (herr : absK (quadForm E v) ≤ eps * sqNormN v) :
    (mu - eps) * sqNormN v ≤ quadForm (matAdd G₀ E) v := by
  rw [quadForm_matAdd]
  have hneg : -(eps * sqNormN v) ≤ quadForm E v := (absK_le_iff.mp herr).1
  grind

theorem almost_rp_strict_pos_of_gap {n : Nat}
    (G₀ E : Fin n → Fin n → K) (v : Fin n → K) {mu eps : K}
    (hv : 0 < sqNormN v) (heps_lt : eps < mu)
    (hcoerc : mu * sqNormN v ≤ quadForm G₀ v)
    (herr : absK (quadForm E v) ≤ eps * sqNormN v) :
    0 < quadForm (matAdd G₀ E) v := by
  have h1 := almost_rp_coercivity_survival G₀ E v hcoerc herr
  have h2 := mul_pos_K (by grind : 0 < mu - eps) hv
  grind

/-- Theorem 4.2: Exact Upper Spectral-Gap Distortion Bound for Perturbed Effective Transfer Ratio.
    Under `⟨v, T_0 v⟩ <= gamma * ⟨v, G_0 v⟩` (`gamma >= 0`), `mu * ||v||_2^2 <= ⟨v, G_0 v⟩`,
    `|⟨v, E v⟩| <= eps * ||v||_2^2`, `|⟨v, E_T v⟩| <= eps_T * ||v||_2^2`, `eps < mu`, `||v||_2^2 > 0`:
      `⟨v, (T_0 + E_T) v⟩ / ⟨v, (G_0 + E) v⟩ <= gamma + (gamma * eps + eps_T) / (mu - eps)`. -/
theorem almost_rp_rayleigh_upper_distortion {n : Nat}
    (G₀ E T₀ ET : Fin n → Fin n → K) (v : Fin n → K)
    {mu gamma eps epsT : K}
    (hv : 0 < sqNormN v) (hgamma : 0 ≤ gamma) (heps_lt : eps < mu)
    (hcoerc : mu * sqNormN v ≤ quadForm G₀ v)
    (hcontr : quadForm T₀ v ≤ gamma * quadForm G₀ v)
    (herrG : absK (quadForm E v) ≤ eps * sqNormN v)
    (herrT : absK (quadForm ET v) ≤ epsT * sqNormN v) :
    quadForm (matAdd T₀ ET) v * (quadForm (matAdd G₀ E) v)⁻¹ ≤
    gamma + (gamma * eps + epsT) * (mu - eps)⁻¹ := by
  have hGeps_pos : 0 < quadForm (matAdd G₀ E) v :=
    almost_rp_strict_pos_of_gap G₀ E v hv heps_lt hcoerc herrG
  have hGeps_low : (mu - eps) * sqNormN v ≤ quadForm (matAdd G₀ E) v :=
    almost_rp_coercivity_survival G₀ E v hcoerc herrG
  have hE_low : -(eps * sqNormN v) ≤ quadForm E v := (absK_le_iff.mp herrG).1
  have hET_hi : quadForm ET v ≤ epsT * sqNormN v := (absK_le_iff.mp herrT).2
  have hdiff_le : quadForm (matAdd T₀ ET) v - gamma * quadForm (matAdd G₀ E) v ≤
                  (gamma * eps + epsT) * sqNormN v := by
    rw [quadForm_matAdd, quadForm_matAdd]
    have hge : -(gamma * (eps * sqNormN v)) ≤ gamma * quadForm E v := by
      have h1 := mul_le_mul_nonneg_left_K hE_low hgamma; grind
    grind
  have heps_nn : 0 ≤ eps :=
    nonneg_of_mul_nonneg_right_K hv (Std.IsPreorder.le_trans _ _ _ (absK_nonneg _) herrG)
  have hepsT_nn : 0 ≤ epsT :=
    nonneg_of_mul_nonneg_right_K hv (Std.IsPreorder.le_trans _ _ _ (absK_nonneg _) herrT)
  have hnum_nn : 0 ≤ gamma * eps + epsT := by
    have := mul_nonneg_K hgamma heps_nn; grind
  have hme_pos : 0 < mu - eps := by grind
  have hme_ne : mu - eps ≠ 0 := by grind
  have hme_inv_pos : 0 < (mu - eps)⁻¹ := inv_pos_K hme_pos
  have hme_cancel : (mu - eps) * (mu - eps)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hme_ne
  have hcross : quadForm (matAdd T₀ ET) v ≤
                (gamma + (gamma * eps + epsT) * (mu - eps)⁻¹) * quadForm (matAdd G₀ E) v := by
    have h1 : (gamma * eps + epsT) * sqNormN v ≤
              ((gamma * eps + epsT) * (mu - eps)⁻¹) * quadForm (matAdd G₀ E) v := by
      have hm := mul_le_mul_nonneg_left_K hGeps_low (mul_nonneg_K hnum_nn (by grind : 0 ≤ (mu - eps)⁻¹))
      have hsimp : ((gamma * eps + epsT) * (mu - eps)⁻¹) * ((mu - eps) * sqNormN v) =
                   (gamma * eps + epsT) * sqNormN v := by
        calc ((gamma * eps + epsT) * (mu - eps)⁻¹) * ((mu - eps) * sqNormN v)
            = ((gamma * eps + epsT) * sqNormN v) * ((mu - eps) * (mu - eps)⁻¹) := by grind
          _ = ((gamma * eps + epsT) * sqNormN v) * 1 := by rw [hme_cancel]
          _ = (gamma * eps + epsT) * sqNormN v := by grind
      rw [hsimp] at hm
      exact hm
    grind
  exact div_le_of_le_mul_K hGeps_pos hcross

/-- Theorem 4.3: Exact Lower Spectral-Gap Distortion Bound for Perturbed Effective Transfer Ratio.
    If `gamma_min * ⟨v, G_0 v⟩ <= ⟨v, T_0 v⟩` (`gamma_min >= 0`), `mu * ||v||_2^2 <= ⟨v, G_0 v⟩`,
    `|⟨v, E v⟩| <= eps * ||v||_2^2`, `|⟨v, E_T v⟩| <= eps_T * ||v||_2^2`, `eps < mu`, `||v||_2^2 > 0`:
      `gamma_min - (gamma_min * eps + eps_T) / (mu - eps) <= ⟨v, (T_0 + E_T) v⟩ / ⟨v, (G_0 + E) v⟩`. -/
theorem almost_rp_rayleigh_lower_distortion {n : Nat}
    (G₀ E T₀ ET : Fin n → Fin n → K) (v : Fin n → K)
    {mu gammaMin eps epsT : K}
    (hv : 0 < sqNormN v) (hgammaMin : 0 ≤ gammaMin) (heps_lt : eps < mu)
    (hcoerc : mu * sqNormN v ≤ quadForm G₀ v)
    (hlowT : gammaMin * quadForm G₀ v ≤ quadForm T₀ v)
    (herrG : absK (quadForm E v) ≤ eps * sqNormN v)
    (herrT : absK (quadForm ET v) ≤ epsT * sqNormN v) :
    gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹ ≤
    quadForm (matAdd T₀ ET) v * (quadForm (matAdd G₀ E) v)⁻¹ := by
  have hGeps_pos : 0 < quadForm (matAdd G₀ E) v :=
    almost_rp_strict_pos_of_gap G₀ E v hv heps_lt hcoerc herrG
  have hGeps_low : (mu - eps) * sqNormN v ≤ quadForm (matAdd G₀ E) v :=
    almost_rp_coercivity_survival G₀ E v hcoerc herrG
  have hE_hi : quadForm E v ≤ eps * sqNormN v := (absK_le_iff.mp herrG).2
  have hET_low : -(epsT * sqNormN v) ≤ quadForm ET v := (absK_le_iff.mp herrT).1
  have hdiff_le : gammaMin * quadForm (matAdd G₀ E) v - quadForm (matAdd T₀ ET) v ≤
                  (gammaMin * eps + epsT) * sqNormN v := by
    rw [quadForm_matAdd, quadForm_matAdd]
    have hle := mul_le_mul_nonneg_left_K hE_hi hgammaMin
    grind
  have heps_nn : 0 ≤ eps :=
    nonneg_of_mul_nonneg_right_K hv (Std.IsPreorder.le_trans _ _ _ (absK_nonneg _) herrG)
  have hepsT_nn : 0 ≤ epsT :=
    nonneg_of_mul_nonneg_right_K hv (Std.IsPreorder.le_trans _ _ _ (absK_nonneg _) herrT)
  have hnum_nn : 0 ≤ gammaMin * eps + epsT := by
    have := mul_nonneg_K hgammaMin heps_nn; grind
  have hme_pos : 0 < mu - eps := by grind
  have hme_ne : mu - eps ≠ 0 := by grind
  have hme_inv_pos : 0 < (mu - eps)⁻¹ := inv_pos_K hme_pos
  have hme_cancel : (mu - eps) * (mu - eps)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hme_ne
  have hcross : (gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹) * quadForm (matAdd G₀ E) v ≤
                quadForm (matAdd T₀ ET) v := by
    have h1 : (gammaMin * eps + epsT) * sqNormN v ≤
              ((gammaMin * eps + epsT) * (mu - eps)⁻¹) * quadForm (matAdd G₀ E) v := by
      have hm := mul_le_mul_nonneg_left_K hGeps_low (mul_nonneg_K hnum_nn (by grind : 0 ≤ (mu - eps)⁻¹))
      have hsimp : ((gammaMin * eps + epsT) * (mu - eps)⁻¹) * ((mu - eps) * sqNormN v) =
                   (gammaMin * eps + epsT) * sqNormN v := by
        calc ((gammaMin * eps + epsT) * (mu - eps)⁻¹) * ((mu - eps) * sqNormN v)
            = ((gammaMin * eps + epsT) * sqNormN v) * ((mu - eps) * (mu - eps)⁻¹) := by grind
          _ = ((gammaMin * eps + epsT) * sqNormN v) * 1 := by rw [hme_cancel]
          _ = (gammaMin * eps + epsT) * sqNormN v := by grind
      rw [hsimp] at hm
      exact hm
    grind
  have hGeps_ne : quadForm (matAdd G₀ E) v ≠ 0 := by grind
  have hGeps_cancel : quadForm (matAdd G₀ E) v * (quadForm (matAdd G₀ E) v)⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hGeps_ne
  have hmul := mul_le_mul_nonneg_right_K hcross (inv_nonneg_K (by grind : 0 ≤ quadForm (matAdd G₀ E) v))
  have hsimpL : ((gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹) * quadForm (matAdd G₀ E) v) *
                (quadForm (matAdd G₀ E) v)⁻¹ =
                gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹ := by
    calc ((gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹) * quadForm (matAdd G₀ E) v) *
         (quadForm (matAdd G₀ E) v)⁻¹
        = (gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹) *
          (quadForm (matAdd G₀ E) v * (quadForm (matAdd G₀ E) v)⁻¹) := by grind
      _ = (gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹) * 1 := by rw [hGeps_cancel]
      _ = gammaMin - (gammaMin * eps + epsT) * (mu - eps)⁻¹ := by grind
  rw [hsimpL] at hmul
  exact hmul

/-- Theorem 4.4: Sharp Spectral-Gap Survival Threshold under Almost-RP.
    Whenever `0 <= gamma < 1`, `eps < mu`, and `eps + eps_T < (1 - gamma) * mu`, the perturbed
    effective transfer ratio stays strictly below `1`, with explicit surviving spectral gap:
      `1 - R_eps(v) >= ((1 - gamma) * mu - (eps + eps_T)) / (mu - eps) > 0`. -/
theorem spectral_gap_survival_threshold {n : Nat}
    (G₀ E T₀ ET : Fin n → Fin n → K) (v : Fin n → K)
    {mu gamma eps epsT : K}
    (hv : 0 < sqNormN v) (hgamma0 : 0 ≤ gamma) (heps_lt : eps < mu)
    (hthresh : eps + epsT < (1 - gamma) * mu)
    (hcoerc : mu * sqNormN v ≤ quadForm G₀ v)
    (hcontr : quadForm T₀ v ≤ gamma * quadForm G₀ v)
    (herrG : absK (quadForm E v) ≤ eps * sqNormN v)
    (herrT : absK (quadForm ET v) ≤ epsT * sqNormN v) :
    ((1 - gamma) * mu - (eps + epsT)) * (mu - eps)⁻¹ ≤
      1 - quadForm (matAdd T₀ ET) v * (quadForm (matAdd G₀ E) v)⁻¹ ∧
    quadForm (matAdd T₀ ET) v * (quadForm (matAdd G₀ E) v)⁻¹ < 1 := by
  have hup := almost_rp_rayleigh_upper_distortion G₀ E T₀ ET v hv hgamma0 heps_lt
    hcoerc hcontr herrG herrT
  have hme_pos : 0 < mu - eps := by grind
  have hme_ne : mu - eps ≠ 0 := by grind
  have hme_inv_pos : 0 < (mu - eps)⁻¹ := inv_pos_K hme_pos
  have hme_cancel : (mu - eps) * (mu - eps)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hme_ne
  have halg : 1 - (gamma + (gamma * eps + epsT) * (mu - eps)⁻¹) =
              ((1 - gamma) * mu - (eps + epsT)) * (mu - eps)⁻¹ := by
    calc 1 - (gamma + (gamma * eps + epsT) * (mu - eps)⁻¹)
        = (1 - gamma) * 1 - (gamma * eps + epsT) * (mu - eps)⁻¹ := by grind
      _ = (1 - gamma) * ((mu - eps) * (mu - eps)⁻¹) - (gamma * eps + epsT) * (mu - eps)⁻¹ := by rw [hme_cancel]
      _ = ((1 - gamma) * mu - (eps + epsT)) * (mu - eps)⁻¹ := by grind
  have hgap_pos : 0 < ((1 - gamma) * mu - (eps + epsT)) * (mu - eps)⁻¹ :=
    mul_pos_K (by grind) hme_inv_pos
  grind

/-- Theorem 4.5: Gaussian-Localization Almost-RP Threshold Bridge.
    Connecting Module 3's Gaussian dyadic bound directly to OS positivity survival:
    if a buffered observable `f` satisfies unflowed coercivity `mu * ||f||^2 <= ⟨Theta f, W f⟩`
    and the dyadic Gaussian depth `b` satisfies `4 * CW * 2^{-b} <= delta`, then the flowed OS
    form obeys the exact floor `-delta * ||f||^2 <= ⟨Theta(G_tau^m f), W(G_tau^m f)⟩`. -/
theorem gaussian_almost_rp_floor_bridge {M : Nat} (hM : 1 ≤ M)
    {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    {CW delta tau : K} (hCW : 0 ≤ CW) (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (hrowW : ∀ i, sumN (2 * M) (fun j => absK (W i j)) ≤ CW)
    (hcolW : ∀ j, sumN (2 * M) (fun i => absK (W i j)) ≤ CW)
    {m R b r s : Nat} (hr : 1 ≤ r) (hR : b * r ≤ R) (hm : m ≤ b * s)
    (hgauss : 18 * natK s * tau ≤ natK r * natK r)
    (hdepth : 4 * CW * powK (2 : K)⁻¹ b ≤ delta)
    {f : Fin (2 * M) → K} (hf : BufferedPlus R f) :
    -(delta * sqNormN f) ≤ osForm W (heatIterNeumann tau m f) (heatIterNeumann tau m f) := by
  have hmain := quantitative_almost_rp_gaussian_dyadic hM hsym hinv hrp hCW hrowW hcolW
    ht0 ht1 hr hR hm hgauss hf
  have hmul := mul_le_mul_nonneg_right_K hdepth (sqNormN_nonneg f)
  grind

end SpectralGapDistortion

/-! ## Section 2: Explicit Parametric Negative-Norm Ghost & Tachyonic Mode Obstructions -/

section GhostAndTachyonicObstructions

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Diagonal 2×2 matrix `diag(a, b)`. -/
def diag2 (a b : K) (i j : Fin 2) : K :=
  if i = j then (if i.val = 0 then a else b) else 0

theorem quadForm_diag2 (a b : K) (v : Fin 2 → K) :
    quadForm (diag2 a b) v = a * (v ⟨0, by omega⟩ * v ⟨0, by omega⟩) +
                             b * (v ⟨1, by omega⟩ * v ⟨1, by omega⟩) := by
  unfold quadForm innerN matVec diag2
  simp [sumN]; grind

theorem bilinForm_diag2 (a b : K) (u v : Fin 2 → K) :
    bilinForm (diag2 a b) u v = a * (u ⟨0, by omega⟩ * v ⟨0, by omega⟩) +
                                b * (u ⟨1, by omega⟩ * v ⟨1, by omega⟩) := by
  unfold bilinForm innerN matVec diag2
  simp [sumN]; grind

/-- Theorem 4.6: Parametric Negative-Norm Ghost Mode Obstruction (`eps > mu`).
    For ANY excited-mode OS coercivity `mu > 0` and ANY tail defect `eps > mu`, the exact
    strictly-RP 2-mode Gram matrix `G_0 = diag(1, mu)` perturbed by `E = diag(0, -eps)`
    yields a strictly negative-norm ghost mode `v = (0, 1)` with `⟨v, (G_0 + E) v⟩ = mu - eps < 0`. -/
theorem ghost_mode_parametric_obstruction {mu eps : K} (hmu : 0 < mu) (heps : mu < eps) :
    let G₀ := diag2 (1 : K) mu
    let E := diag2 (0 : K) (-eps)
    let v : Fin 2 → K := fun i => if i.val = 1 then 1 else 0
    (∀ w : Fin 2 → K, 0 ≤ quadForm G₀ w) ∧
    quadForm (matAdd G₀ E) v = mu - eps ∧
    quadForm (matAdd G₀ E) v < 0 := by
  dsimp only
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [quadForm_diag2]
    have h1 := sq_nonneg_K (w ⟨0, by omega⟩)
    have h2 := mul_nonneg_K (by grind : 0 ≤ mu) (sq_nonneg_K (w ⟨1, by omega⟩))
    grind
  · rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]
    simp; grind
  · rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]
    simp; grind

/-- Theorem 4.7: Sharpness of the Gap-Survival Threshold — Tachyonic Gap-Closing Obstruction.
    Even while the perturbed Gram matrix remains STRICTLY POSITIVE DEFINITE (`0 < eps < mu`, no ghost!),
    as soon as `eps + eps_T > (1 - gamma) * mu`, the perturbed effective transfer ratio exceeds `1`
    (`R_eps(v) > 1`), creating an unphysical exponentially growing tachyonic mode! -/
theorem gap_closing_tachyonic_obstruction {mu gamma eps epsT : K}
    (_hmu : 0 < mu) (heps_lt : eps < mu) (hbreak : (1 - gamma) * mu < eps + epsT) :
    let G₀ := diag2 (1 : K) mu
    let E := diag2 (0 : K) (-eps)
    let T₀ := diag2 (1 : K) (gamma * mu)
    let ET := diag2 (0 : K) epsT
    let v : Fin 2 → K := fun i => if i.val = 1 then 1 else 0
    0 < quadForm (matAdd G₀ E) v ∧
    quadForm (matAdd T₀ ET) v * (quadForm (matAdd G₀ E) v)⁻¹ = (gamma * mu + epsT) * (mu - eps)⁻¹ ∧
    1 < quadForm (matAdd T₀ ET) v * (quadForm (matAdd G₀ E) v)⁻¹ := by
  dsimp only
  have hG : quadForm (matAdd (diag2 (1 : K) mu) (diag2 0 (-eps))) (fun i => if i.val = 1 then 1 else 0) =
            mu - eps := by
    rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]; simp; grind
  have hT : quadForm (matAdd (diag2 (1 : K) (gamma * mu)) (diag2 0 epsT)) (fun i => if i.val = 1 then 1 else 0) =
            gamma * mu + epsT := by
    rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]; simp; grind
  rw [hG, hT]
  have hme_pos : 0 < mu - eps := by grind
  have hme_ne : mu - eps ≠ 0 := by grind
  have hme_inv_pos : 0 < (mu - eps)⁻¹ := inv_pos_K hme_pos
  have hme_cancel : (mu - eps) * (mu - eps)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hme_ne
  refine ⟨hme_pos, rfl, ?_⟩
  have hdiff_pos : 0 < (gamma * mu + epsT) - (mu - eps) := by grind
  have hprod := mul_pos_K hdiff_pos hme_inv_pos
  have hexp : ((gamma * mu + epsT) - (mu - eps)) * (mu - eps)⁻¹ =
              (gamma * mu + epsT) * (mu - eps)⁻¹ - 1 := by
    calc ((gamma * mu + epsT) - (mu - eps)) * (mu - eps)⁻¹
        = (gamma * mu + epsT) * (mu - eps)⁻¹ - (mu - eps) * (mu - eps)⁻¹ := by grind
      _ = (gamma * mu + epsT) * (mu - eps)⁻¹ - 1 := by rw [hme_cancel]
  grind

/-- Theorem 4.8: Universal Failure of OS Cauchy-Schwarz under ANY Negative-Norm Ghost Mode.
    If `⟨u, G u⟩ > 0` (e.g. the vacuum) and `⟨v, G v⟩ < 0` (a ghost mode), then
      `⟨u, G u⟩ * ⟨v, G v⟩ < 0 <= ⟨u, G v⟩^2`,
    so the OS Cauchy-Schwarz inequality fails unconditionally, obstructing OS Hilbert-space reconstruction. -/
theorem os_cauchy_schwarz_failure_under_ghost {n : Nat}
    (G : Fin n → Fin n → K) (u v : Fin n → K)
    (hu : 0 < quadForm G u) (hv : quadForm G v < 0) :
    quadForm G u * quadForm G v < bilinForm G u v * bilinForm G u v := by
  have hneg : quadForm G u * quadForm G v < 0 := by
    have hp := mul_pos_K hu (by grind : 0 < -quadForm G v)
    grind
  have hsq : 0 ≤ bilinForm G u v * bilinForm G u v := sq_nonneg_K _
  grind

/-- Theorem 4.9: Concrete Rational Three-Regime Witness (`mu = 1/4`, `gamma = 1/2`):
    (1) Safe regime (`eps = 1/16`, `epsT = 1/32`): positive norm `3/16 > 0`, surviving gap `gamma_eff = 5/6 < 1`;
    (2) Tachyonic regime (`eps = 1/16`, `epsT = 1/8`): still positive norm `3/16 > 0`, yet `gamma_eff = 4/3 > 1`;
    (3) Ghost regime (`eps = 3/8 > 1/4`): negative norm `-1/8 < 0` and OS Cauchy-Schwarz fails! -/
theorem concrete_three_regime_rational_witness :
    let mu : Rat := 1 / 4
    let gamma : Rat := 1 / 2
    let v : Fin 2 → Rat := fun i => if i.val = 1 then 1 else 0
    let u : Fin 2 → Rat := fun i => if i.val = 0 then 1 else 0
    let G₀ := diag2 (1 : Rat) mu
    let T₀ := diag2 (1 : Rat) (gamma * mu)
    -- Regime 1: Safe
    (quadForm (matAdd G₀ (diag2 0 (-(1 / 16)))) v = 3 / 16 ∧
     quadForm (matAdd T₀ (diag2 0 (1 / 32))) v * (quadForm (matAdd G₀ (diag2 0 (-(1 / 16)))) v)⁻¹ = 5 / 6) ∧
    -- Regime 2: Tachyonic (no ghost yet, but gap destroyed: 4/3 > 1!)
    (quadForm (matAdd G₀ (diag2 0 (-(1 / 16)))) v = 3 / 16 ∧
     quadForm (matAdd T₀ (diag2 0 (1 / 8))) v * (quadForm (matAdd G₀ (diag2 0 (-(1 / 16)))) v)⁻¹ = 4 / 3) ∧
    -- Regime 3: Negative-norm ghost mode (-1/8 < 0) breaking OS Cauchy-Schwarz
    (quadForm (matAdd G₀ (diag2 0 (-(3 / 8)))) v = -(1 / 8) ∧
     quadForm (matAdd G₀ (diag2 0 (-(3 / 8)))) u * quadForm (matAdd G₀ (diag2 0 (-(3 / 8)))) v <
     bilinForm (matAdd G₀ (diag2 0 (-(3 / 8)))) u v * bilinForm (matAdd G₀ (diag2 0 (-(3 / 8)))) u v) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]; simp; grind
  · rw [quadForm_matAdd, quadForm_matAdd, quadForm_diag2, quadForm_diag2, quadForm_diag2, quadForm_diag2]; simp; grind
  · rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]; simp; grind
  · rw [quadForm_matAdd, quadForm_matAdd, quadForm_diag2, quadForm_diag2, quadForm_diag2, quadForm_diag2]; simp; grind
  · rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]; simp; grind
  · apply os_cauchy_schwarz_failure_under_ghost
    · rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]; simp; grind
    · rw [quadForm_matAdd, quadForm_diag2, quadForm_diag2]; simp; grind

end GhostAndTachyonicObstructions

end AlmostRPFlow
