import OMAReductions.R_mo_235576_R2_H1_R1

-- Credit: @mwbimh

namespace TwoPrimeDescent

/-- Two integral root exchanges in the symmetric divisor-sum conic. -/
theorem no_pair (K P Q : ℤ) (hk : 3 ≤ K) (pbig : K+1 < P) (pbound : P ≤ 2*K)
    (pq : P ≤ Q) (qbound : Q ≤ K^2) (pk : P%12=0) (qk : Q%12=0) (kres : K%12=3)
    (eqn : (P*Q)^2 + (3*K-1-(K+1)*(P+Q))*(P*Q)+(P+Q)*(P+Q-(K+1))=0) : False := by
  let S := P+Q
  let T := P*Q
  let A := (K+1)*S-3*K+1-T
  let B := (K+1)*(A+1)-S
  have tpos : 0 < T := mul_pos (by omega) (by omega)
  have spos : 0 < S := by dsimp [S]; omega
  have sL : 0 < S-(K+1) := by dsimp [S]; omega
  have root1 : T*A=S*(S-(K+1)) := by
    dsimp [S,T,A]
    linear_combination -eqn
  have root2 : S*B=A*(A+3*K-1) := by
    dsimp [S,T,A,B]
    linear_combination -eqn
  have apos : 0 < A := pos_of_mul_pos_right (root1 ▸ mul_pos spos sL) tpos.le
  have coeff : 0 < A+3*K-1 := by omega
  have bpos : 0 < B := pos_of_mul_pos_right (root2 ▸ mul_pos apos coeff) spos.le
  have step : 2*P*(S-(K+1)) ≤ 3*T := by
    dsimp [S,T]
    nlinarith [mul_nonneg (show 0≤P by omega) (show 0≤Q-2*(P-(K+1)) by omega)]
  have ab : 2*P*A ≤ 3*S := by
    apply le_of_mul_le_mul_left (a := T) _ tpos
    calc T*(2*P*A) = 2*P*(T*A) := by ring
         _ = S*(2*P*(S-(K+1))) := by rw [root1]; ring
         _ ≤ S*(3*T) := by gcongr
         _ = T*(3*S) := by ring
  have sb : S ≤ (K+1)*P := by
    dsimp [S]
    nlinarith [mul_nonneg (show 0≤K by omega) (show 0≤P-K by omega)]
  have ab2 : 2*A ≤ 3*(K+1) := by
    apply le_of_mul_le_mul_left (a := P) _ (by omega)
    nlinarith
  have bb : 2*P*B ≤ 3*(A+3*K-1) := by
    apply le_of_mul_le_mul_left (a := S) _ spos
    calc S*(2*P*B) = 2*P*(S*B) := by ring
         _ = (2*P*A)*(A+3*K-1) := by rw [root2]; ring
         _ ≤ (3*S)*(A+3*K-1) := by gcongr
         _ = S*(3*(A+3*K-1)) := by ring
  have small : B < 8 := by
    by_contra! big
    nlinarith [mul_nonneg (show 0≤P by omega) (show 0≤B-8 by omega)]
  have modS : S % 12=0 := by dsimp [S]; omega
  have modT : T % 12=0 := by dsimp [T]; rw [Int.mul_emod,pk]; norm_num
  have modA : A % 12=4 := by
    dsimp only [A]
    have prod : (K+1)*S % 12=0 := by rw [Int.mul_emod,modS]; norm_num
    omega
  have modB : B % 12=8 := by
    dsimp only [B]
    have prod : (K+1)*(A+1)%12=8 := by
      rw [Int.mul_emod,show (K+1)%12=4 by omega,show (A+1)%12=5 by omega]
      decide
    omega
  omega

theorem pow_res (t : ℕ) : 3^(t*2+1)%12=3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show (t+1)*2+1=(t*2+1)+2 by omega,pow_add,Nat.mul_mod,ih]
    decide

theorem computed_pair (K p q : ℤ)
    (large : 3 ≤ K) (kp : K < p) (upper : p < 2*K) (pq : p < q)
    (kmod : K%12=3) (pmod : p%12=11) (qmod : q%12=11)
    (quot : K*p^2/(1+(p-K)*(p+1))=q)
    (bad : (K*p^2%(1+(p-K)*(p+1)))*(q+1)=1+(p-K)*(p+1)-1) : False := by
  let D := 1+(p-K)*(p+1)
  let N := K*p^2
  have dpos : 0 < D := by dsimp [D]; nlinarith [mul_pos (show 0<p-K by omega) (show 0<p+1 by omega)]
  have parts := Int.emod_add_ediv_mul N D
  change N/D=q at quot
  rw [quot] at parts
  have rr : N%D=N-q*D := by linarith
  change N%D*(q+1)=D-1 at bad
  rw [rr] at bad
  have qD : q*D ≤ N := by linarith [Int.emod_nonneg N dpos.ne']
  have d2 : 2*p < D := by
    dsimp [D]
    nlinarith [mul_nonneg (show 0≤p-K-2 by omega) (show 0≤p+1 by omega)]
  have dk : p^2 < K*D := by
    nlinarith [mul_pos (show 0 < p by omega) (show 0 < 2*K-p by omega),
      mul_pos (show 0 < K by omega) (sub_pos.mpr d2)]
  have q2 : q < K^2 := by
    by_contra! big
    dsimp [N] at qD
    nlinarith [mul_nonneg (sub_nonneg.mpr big) dpos.le,
      mul_pos (show 0 < K by omega) (sub_pos.mpr dk)]
  apply no_pair K (p+1) (q+1) large (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) kmod
  dsimp [N,D] at bad
  linear_combination -bad

end TwoPrimeDescent

theorem OMA.solution : OMA.R_mo_235576_R2_H1_R1.H1 := by
  intro t p ht K kp upper _hp pmod N D q pq _hq qmod bad
  have large : 3 ≤ K := by
    change 3 ≤ 3^(t*2+1)
    simpa using (pow_le_pow_right₀ (by decide : 1≤(3:ℕ)) (by omega : 1≤t*2+1))
  have kp' : (K:ℤ) < p := by exact_mod_cast kp
  have dpos : 0 < D := by
    dsimp [D]
    nlinarith [mul_pos (sub_pos.mpr kp') (show 0 < (p:ℤ)+1 by positivity)]
  have qid : N/D=(q:ℤ) := (Int.toNat_of_nonneg (Int.ediv_nonneg (by dsimp [N]; positivity) dpos.le)).symm
  apply TwoPrimeDescent.computed_pair K p q (by exact_mod_cast large) kp' (by exact_mod_cast upper)
    (by exact_mod_cast pq) (by exact_mod_cast TwoPrimeDescent.pow_res t)
    (by exact_mod_cast pmod) (by exact_mod_cast qmod) qid bad
