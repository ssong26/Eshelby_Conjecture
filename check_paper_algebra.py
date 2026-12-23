"""Exact symbolic check of 22 algebraic identities used in Eshelby_Conjecture.tex. Requires SymPy."""
from sympy import *
def ok(n,e):
    e=list(e) if isinstance(e,(list,MatrixBase)) else [e]   # a matrix is checked entry by entry
    r=[simplify(x) for x in e]; print('OK  ' if all(x==0 for x in r) else 'FAIL',n,'' if all(x==0 for x in r) else r)
z=Matrix(symbols('z1:4',real=True)); c,nu,k1,k3,mu,eta,d=symbols('c nu k1 k3 mu eta delta',real=True)
r=sqrt(z.dot(z)); e3=Matrix([0,0,1]); g=lambda f:Matrix([diff(f,s) for s in z]); lap=lambda f:sum(diff(f,s,2) for s in z)
ok('Lap|z| = 2/|z|',lap(r)-2/r); ok('Lap(1/|z|) = 0',lap(1/r))
kap=diff(-r/(8*pi),z[2],2)-c*(-1/(4*pi*r)); f=diff(-1/(4*pi*r),z[2])
ok('kappa',kap-(-(1/r-z[2]**2/r**3)/(8*pi)+c/(4*pi*r))); ok('f',f-z[2]/(4*pi*r**3))
ok('grad kappa',g(kap)-(z/r**3+2*z[2]*e3/r**3-3*z[2]**2*z/r**5-2*c*z/r**3)/(8*pi))
ok('b, eq (3)',g(kap)-f*e3-z/(8*pi*r**3)*(1-2*c-3*z[2]**2/r**2))
# Lemma 3 in Fourier variables: d_j -> I x_j, chi -> X
x=Matrix(symbols('x1:4',real=True)); X=symbols('X'); q=x.dot(x); D=I*x
N=-X/q; H=X/q**2; K=D[2]**2*H-c*N; F=D[2]*N; B=D*K-F*e3; L=-q
ok('div B, eq (2)',D.dot(B)+c*X)
v=D*K-2*(1-nu)*F*e3; dv=D.dot(v)
ok('div v',dv-((2*nu-1)*D[2]*F-c*X)); ok('Lap v',L*v-(D*(D[2]*F-c*X)-2*(1-nu)*D[2]*X*e3))
lhs=mu*(L*v+D*dv/(1-2*nu)); ok('Navier of v',lhs+2*mu*(1-nu)*(c/(1-2*nu)*D*X+D[2]*X*e3))
C=-(k3-k1)/(2*mu*(1-nu)); sub={c:k1*(1-2*nu)/(k3-k1)}
ok('C*v solves (1)',(C*lhs).subs(sub)-diag(k1,k1,k3)*D*X)
lam=2*mu*nu/(1-2*nu); ok('mu/(1-2nu) = lambda+mu',mu/(1-2*nu)-lam-mu)
ok('curl v',[D[2]*v[j]-D[j]*v[2]-2*(1-nu)*D[j]*F for j in(0,1)])
M=-mu*q*eye(3)-(lam+mu)*x*x.T; ok('M eigenvector x',M*x+(lam+2*mu)*q*x); ok('det M',M.det()+mu**2*(lam+2*mu)*q**3)
u=[Function(n)(*z) for n in 'abc']; ep=lambda i,j:(diff(u[i],z[j])+diff(u[j],z[i]))/2
ok('d_ij u_k',[diff(u[k],z[i],z[j])-(diff(ep(j,k),z[i])+diff(ep(i,k),z[j])-diff(ep(i,j),z[k])) for i in range(3) for j in range(3) for k in range(3)])
# Lemma 4
S=Matrix(3,3,lambda i,j:Symbol('s%d%d'%(min(i,j),max(i,j)),real=True)); s=Matrix(symbols('w1:4',real=True)); A=eye(3)+eta*S
y=Matrix(symbols('y1:4',real=True))  # s = A y avoids the inverse
s_=A*y; X1=z+eta/2*y
ok('completed square',(z.dot(z)+eta*(z.dot(S*z)+s_.dot(z)))-((X1.T*A*X1)[0]-eta**2/4*s_.dot(y)))
S0=S.subs(S[2,2],-S[0,0]-S[1,1]); dt=expand((eye(3)+eta*S0).det()); ok('det A = 1+O(eta^2)',[dt.coeff(eta,0)-1,dt.coeff(eta,1)])
a2,b2=symbols('a2 b2',real=True); vol=(1+a2*eta**2)**Rational(-1,2)*(1-eta*d+b2*eta**2)**Rational(3,2)
ok('volume ratio',diff(vol,eta).subs(eta,0)+Rational(3,2)*d)
nn=symbols('nu')
ok('c=1/2 <-> 3-4nu',(k1*(1-2*nu)/(k3-k1)).subs(k3,(3-4*nu)*k1)-Rational(1,2)); ok('c=-1 <-> 2nu',(k1*(1-2*nu)/(k3-k1)).subs(k3,2*nu*k1)+1)
G=Matrix(3,3,lambda i,j:Symbol('g%d%d'%(min(i,j),max(i,j)))); AA=Matrix(3,3,symbols('a:9')); ok('trace identity (5)',(G.adjugate()*AA*G/3).trace()-G.det()*AA.trace()/3)
print('control (sign of f flipped must fail):'); ok('  b with wrong sign',g(kap)+f*e3-z/(8*pi*r**3)*(1-2*c-3*z[2]**2/r**2))
